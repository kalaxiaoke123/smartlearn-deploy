# -*- coding: utf-8 -*-
"""
Python 智慧学伴平台（单文件版）
================================
《Python 语言程序设计》课程大作业 · Streamlit + SQLite 实现
功能一览
--------
教师端
    · 从题库中选择题目，发布课堂任务
    · 按题目 / 知识点查看作答人数、正确率、典型错误
    · 查看"重试后的变化"（首答正确率 → 最终正确率，以及由错转对的人数）
    · 根据最薄弱的知识点一键发布巩固练习
学生端
    · 查看教师发布的任务，逐题作答
    · 在代码框中编写并提交代码，自动判题并给出逐条用例反馈
    · 支持修改后反复提交，查看自己的练习记录和学习建议
运行方式
--------
    pip install -r requirements.txt      # 只需要安装 streamlit
    streamlit run app.py
数据存储
--------
    同目录下的 smartlearn.db（SQLite，免安装）。首次运行自动建表，
    并写入一批匿名示例数据，方便直接演示教师端的统计面板。
判题方式
--------
    学生代码在**独立的 Python 子进程**中执行（subprocess + 超时保护），
    子进程加载隐藏用例、把结果以 JSON 回传，主进程只负责展示，
    因此学生代码出错或死循环不会拖垮 Web 应用。
"""
from __future__ import annotations
import ast
import html as html_lib
import json
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from contextlib import closing
from datetime import datetime, timedelta
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple
import streamlit as st
# =============================================================================
# 1. 基础配置
# =============================================================================
APP_NAME = "Python 智慧学伴"
APP_SUBTITLE = "教师发布任务 · 学生在线作答 · 自动判题与学情分析"
DB_PATH = Path(__file__).resolve().parent / "smartlearn.db"
KP_BASIC = "基础语法与数据类型"
KP_CONTROL = "控制结构"
KP_FUNC = "函数与递归"
KP_ORDER = [KP_BASIC, KP_CONTROL, KP_FUNC]
ROLE_STUDENT = "🎓 学生端"
ROLE_TEACHER = "🧑‍🏫 教师端"
CODE_TIMEOUT = 8  # 单次判题最长秒数
SENTINEL = "@@SMARTLEARN@@"
FEEDBACK_TITLES = {
    "passed": "回答正确",
    "wrong": "结果不正确",
    "syntax": "代码有语法错误",
    "runtime": "代码运行时出错",
    "timeout": "代码运行超时",
    "blocked": "检测到不允许的写法",
    "env_error": "判题环境异常",
}
ERROR_LABELS = {
    "passed": "通过",
    "syntax": "语法错误",
    "runtime": "运行时报错",
    "wrong_answer": "结果不符",
    "timeout": "运行超时",
    "blocked": "违规代码",
}
esc = html_lib.escape
# =============================================================================
# 2. 判题子进程脚本（会被写入临时目录，用 sys.executable 独立执行）
# =============================================================================
RUNNER_SOURCE = r'''
# -*- coding: utf-8 -*-
"""学生代码执行器：读取 spec.json -> 执行代码 -> 逐条跑用例 -> 输出一行 JSON。"""
import contextlib
import io
import json
import math
import sys
import traceback
SENTINEL = "@@SMARTLEARN@@"
class CappedBuffer(io.StringIO):
    """限制捕获输出的大小，防止学生代码疯狂 print 撑爆内存。"""
    def __init__(self, limit=20000):
        super().__init__()
        self._limit = limit
        self._size = 0
    def write(self, s):
        if self._size >= self._limit:
            return len(s)
        self._size += len(s)
        return super().write(s)
def norm(text):
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    lines = [ln.rstrip() for ln in text.split("\n")]
    while lines and lines[0] == "":
        lines.pop(0)
    while lines and lines[-1] == "":
        lines.pop()
    return "\n".join(lines)
def jsonable(value):
    try:
        return json.loads(json.dumps(value, ensure_ascii=False))
    except (TypeError, ValueError, RecursionError):
        return repr(value)
def same(got, expected):
    """比较实际结果和期望结果：数字用容差比较，容器递归比较。"""
    if isinstance(got, bool) or isinstance(expected, bool):
        return isinstance(got, bool) and isinstance(expected, bool) and got == expected
    if isinstance(got, (int, float)) and isinstance(expected, (int, float)):
        return math.isclose(float(got), float(expected), rel_tol=1e-9, abs_tol=1e-9)
    if isinstance(got, list) and isinstance(expected, list):
        return len(got) == len(expected) and all(same(a, b) for a, b in zip(got, expected))
    if isinstance(got, dict) and isinstance(expected, dict):
        return set(got.keys()) == set(expected.keys()) and all(same(got[k], expected[k]) for k in expected)
    return got == expected
def line_of(exc):
    line = None
    tb = exc.__traceback__
    while tb is not None:
        if tb.tb_frame.f_code.co_filename == "<你的代码>":
            line = tb.tb_lineno
        tb = tb.tb_next
    return line
def emit(payload):
    sys.stdout.write(SENTINEL + json.dumps(payload, ensure_ascii=False, default=str) + "\n")
    sys.stdout.flush()
def main():
    with io.open(sys.argv[1], "r", encoding="utf-8") as fh:
        spec = json.load(fh)
    code = spec.get("code", "")
    tests = spec.get("tests", [])
    result = {"syntax_error": None, "runtime_error": None, "stdout": "", "tests": []}
    try:
        compiled = compile(code, "<你的代码>", "exec")
    except SyntaxError as exc:
        result["syntax_error"] = {
            "msg": exc.msg,
            "line": exc.lineno,
            "text": (exc.text or "").rstrip(),
        }
        emit(result)
        return
    except (ValueError, RecursionError) as exc:
        result["syntax_error"] = {"msg": str(exc)[:200], "line": 0, "text": ""}
        emit(result)
        return
    namespace = {"__name__": "__student__", "__doc__": None}
    buffer = CappedBuffer()
    try:
        with contextlib.redirect_stdout(buffer):
            exec(compiled, namespace)
    except BaseException as exc:  # noqa: BLE001 - 学生代码可能抛任何异常
        result["runtime_error"] = {
            "type": type(exc).__name__,
            "msg": str(exc)[:300],
            "line": line_of(exc),
            "traceback": traceback.format_exc(limit=4)[-1500:],
        }
        result["stdout"] = buffer.getvalue()[-3000:]
        emit(result)
        return
    result["stdout"] = buffer.getvalue()[-3000:]
    for item in tests:
        case = {"name": item.get("name", "用例"), "kind": item.get("kind", "expr"), "ok": False}
        try:
            if case["kind"] == "print":
                printed = CappedBuffer()
                with contextlib.redirect_stdout(printed):
                    exec(compile(item.get("code", ""), "<用例>", "exec"), namespace)
                got_text = norm(printed.getvalue())
                case["got"] = got_text if len(got_text) <= 600 else got_text[:600] + " …"
                case["ok"] = got_text == norm(item.get("expected", ""))
            else:
                printed = CappedBuffer()
                with contextlib.redirect_stdout(printed):
                    got = eval(compile(item.get("expr", ""), "<用例>", "eval"), namespace)
                case["got"] = jsonable(got)
                case["ok"] = same(case["got"], item.get("expected"))
                extra = printed.getvalue()
                if extra:
                    result["stdout"] = (result["stdout"] + extra)[-3000:]
        except BaseException as exc:  # noqa: BLE001
            case["error"] = {"type": type(exc).__name__, "msg": str(exc)[:300]}
        result["tests"].append(case)
    emit(result)
if __name__ == "__main__":
    try:
        main()
    except SystemExit:
        raise
    except BaseException as exc:  # noqa: BLE001
        emit({"fatal": {"type": type(exc).__name__, "msg": str(exc)[:300]}})
'''
# =============================================================================
# 3. 页面样式（Streamlit 内置组件 + 少量 CSS 美化）
# =============================================================================
CSS = """
<style>
:root {
  --ink: #0f172a;
  --muted: #64748b;
  --line: #e5e7f0;
  --brand: #4f46e5;
  --brand2: #7c3aed;
  --ok: #059669;
  --bad: #dc2626;
  --warn: #d97706;
}
html, body, [class*="st-"] {
  font-family: "Segoe UI", "Microsoft YaHei", "PingFang SC", "Hiragino Sans GB", system-ui, sans-serif;
}
.stApp {
  background:
    radial-gradient(1100px 460px at 108% -8%, #ede9fe 0%, rgba(237, 233, 254, 0) 62%),
    radial-gradient(900px 420px at -10% -6%, #dbeafe 0%, rgba(219, 234, 254, 0) 58%),
    #f7f8fd;
}
.block-container { padding-top: 1.5rem; padding-bottom: 3rem; max-width: 1200px; }
/* ---- 侧边栏 ---- */
section[data-testid="stSidebar"] {
  background: linear-gradient(180deg, #0b1120 0%, #1e1b4b 60%, #312e81 100%);
  border-right: 1px solid rgba(255, 255, 255, 0.06);
}
section[data-testid="stSidebar"] * { color: #e5e7eb; }
section[data-testid="stSidebar"] .stRadio label p { font-weight: 600; font-size: 15px; }
section[data-testid="stSidebar"] hr { border-color: rgba(255, 255, 255, 0.12); }
section[data-testid="stSidebar"] [data-testid="stExpander"] {
  background: rgba(255, 255, 255, 0.05);
  border: 1px solid rgba(255, 255, 255, 0.10);
  border-radius: 12px;
}
section[data-testid="stSidebar"] .stButton > button {
  background: rgba(255, 255, 255, 0.10);
  color: #fff;
  border: 1px solid rgba(255, 255, 255, 0.18);
  border-radius: 10px;
}
/* ---- 顶部横幅 ---- */
.sl-hero {
  position: relative;
  overflow: hidden;
  border-radius: 22px;
  padding: 26px 32px;
  color: #fff;
  background: linear-gradient(120deg, #4f46e5 0%, #6d28d9 46%, #0ea5e9 100%);
  box-shadow: 0 20px 44px -20px rgba(79, 70, 229, 0.75);
  margin-bottom: 20px;
}
.sl-hero h1 { font-size: 27px; font-weight: 800; margin: 8px 0 6px; letter-spacing: 0.5px; }
.sl-hero p { margin: 0; font-size: 14px; opacity: 0.92; }
.sl-hero .tag {
  display: inline-block;
  font-size: 12px;
  padding: 4px 11px;
  border-radius: 999px;
  background: rgba(255, 255, 255, 0.18);
  border: 1px solid rgba(255, 255, 255, 0.26);
  letter-spacing: 0.5px;
}
/* ---- 指标卡 ---- */
.sl-metric {
  background: #fff;
  border: 1px solid var(--line);
  border-radius: 16px;
  padding: 16px 18px 14px;
  box-shadow: 0 10px 26px -18px rgba(15, 23, 42, 0.45);
  height: 100%;
}
.sl-metric .l { font-size: 12.5px; color: var(--muted); letter-spacing: 0.4px; }
.sl-metric .v { font-size: 27px; font-weight: 800; color: var(--ink); line-height: 1.25; }
.sl-metric .v span { font-size: 13px; font-weight: 600; color: var(--muted); margin-left: 4px; }
.sl-metric .s { font-size: 12px; color: var(--muted); margin-top: 2px; }
/* ---- 普通卡片 ---- */
.sl-card {
  background: #fff;
  border: 1px solid var(--line);
  border-radius: 16px;
  padding: 16px 18px;
  box-shadow: 0 10px 26px -20px rgba(15, 23, 42, 0.4);
}
.sl-card h4 { margin: 0 0 8px; font-size: 15px; color: var(--ink); }
/* ---- 通用小胶囊 ---- */
.sl-pill {
  display: inline-block;
  font-size: 12px;
  padding: 3px 10px;
  border-radius: 999px;
  background: #eef2ff;
  color: #4338ca;
  border: 1px solid #e0e7ff;
  margin: 0 6px 6px 0;
}
.sl-pill.diff { background: #ecfeff; color: #0e7490; border-color: #cffafe; }
.sl-pill.done { background: #ecfdf5; color: #047857; border-color: #d1fae5; }
/* ---- 进度条 ---- */
.sl-bar { margin: 10px 0 4px; }
.sl-bar .head { display: flex; justify-content: space-between; font-size: 13px; color: #334155; margin-bottom: 5px; }
.sl-bar .head b { color: var(--ink); }
.sl-track { height: 9px; border-radius: 999px; background: #eef0f7; overflow: hidden; }
.sl-fill { height: 100%; border-radius: 999px; background: linear-gradient(90deg, #6366f1, #8b5cf6); }
.sl-fill.warn { background: linear-gradient(90deg, #f59e0b, #f97316); }
.sl-fill.bad { background: linear-gradient(90deg, #f87171, #dc2626); }
/* ---- 判题反馈 ---- */
.sl-fb {
  border-radius: 14px;
  padding: 14px 18px;
  margin: 12px 0 6px;
  border: 1px solid;
}
.sl-fb.ok { background: #ecfdf5; border-color: #a7f3d0; }
.sl-fb.bad { background: #fef2f2; border-color: #fecaca; }
.sl-fb .t { font-size: 16px; font-weight: 800; margin-bottom: 4px; }
.sl-fb.ok .t { color: var(--ok); }
.sl-fb.bad .t { color: var(--bad); }
.sl-fb .d { font-size: 13.5px; color: #334155; line-height: 1.6; }
.sl-fb .m { font-size: 12px; color: var(--muted); margin-top: 6px; }
/* ---- 典型错误 ---- */
.sl-err {
  border-left: 3px solid #fca5a5;
  background: #fff7f7;
  border-radius: 0 10px 10px 0;
  padding: 8px 12px;
  margin: 6px 0;
  font-size: 13px;
  color: #7f1d1d;
}
.sl-err .who { color: #9a3412; font-size: 12px; margin-top: 2px; }
/* ---- 表格（不依赖 pandas，st.dataframe 在某些机器上会被安全策略拦截）---- */
.sl-table-wrap {
  overflow-x: auto;
  border: 1px solid var(--line);
  border-radius: 14px;
  background: #fff;
  box-shadow: 0 8px 22px -20px rgba(15, 23, 42, 0.4);
}
.sl-table { width: 100%; border-collapse: collapse; font-size: 13px; }
.sl-table th {
  background: #f5f6fb;
  color: #334155;
  text-align: left;
  padding: 10px 12px;
  font-weight: 700;
  white-space: nowrap;
  border-bottom: 1px solid var(--line);
}
.sl-table td {
  padding: 9px 12px;
  border-bottom: 1px solid #eef0f7;
  color: #1e293b;
  vertical-align: top;
  word-break: break-word;
}
.sl-table tbody tr:last-child td { border-bottom: 0; }
.sl-table tbody tr:nth-child(even) { background: #fafbff; }
/* ---- 任务卡 ---- */
.sl-task {
  background: linear-gradient(120deg, #ffffff 0%, #f8faff 100%);
  border: 1px solid var(--line);
  border-radius: 16px;
  padding: 14px 18px;
  margin-bottom: 10px;
}
/* ---- 标签页 ---- */
.stTabs [data-baseweb="tab-list"] {
  gap: 6px;
  background: #fff;
  padding: 6px;
  border-radius: 14px;
  border: 1px solid var(--line);
  box-shadow: 0 8px 22px -20px rgba(15, 23, 42, 0.5);
}
.stTabs [data-baseweb="tab"] { border-radius: 10px; padding: 8px 16px; font-weight: 600; }
.stTabs [aria-selected="true"] {
  background: linear-gradient(120deg, #eef2ff, #ede9fe);
  color: #4338ca !important;
}
/* ---- 按钮 / 输入框 ---- */
.stButton > button[kind="primary"] {
  background: linear-gradient(120deg, #4f46e5, #7c3aed);
  border: 0;
  border-radius: 11px;
  font-weight: 700;
  padding: 0.45rem 1.1rem;
  box-shadow: 0 10px 22px -12px rgba(79, 70, 229, 0.95);
}
.stButton > button[kind="primary"]:hover { filter: brightness(1.07); }
.stButton > button { border-radius: 11px; font-weight: 600; }
textarea {
  font-family: "JetBrains Mono", "Cascadia Code", Consolas, "Courier New", monospace !important;
  font-size: 13.5px !important;
  line-height: 1.55 !important;
}
div[data-testid="stTextArea"] textarea { background: #fbfcff; }
code { font-size: 13px !important; }
</style>
"""
# =============================================================================
# 4. 题库（可在教师端继续发布更多题目，这里先内置 6 道）
# =============================================================================
QUESTION_SEED: List[Dict[str, Any]] = [
    # ---------------------------------------------------------------- Q1
    {
        "kp": KP_BASIC,
        "difficulty": "入门",
        "title": "单词计数：统计词频",
        "description": """**任务**：实现函数 `word_count(text)`，统计一段文本里每个单词出现的次数。
**要求**
1. 用空白字符（空格、换行）把文本切分成单词；
2. 统计时**忽略大小写**，`Hello` 和 `hello` 视为同一个单词；
3. 返回一个字典：键是小写单词，值是出现次数；
4. 传入空字符串时返回空字典 `{}`。
**示例**
```python
>>> word_count("Hello hello world")
{'hello': 2, 'world': 1}
```""",
        "starter_code": '''def word_count(text):
    """统计 text 中每个单词出现的次数，返回 dict。"""
    # TODO: 在这里编写你的代码
    pass
''',
        "solution": '''def word_count(text):
    counts = {}
    for word in text.lower().split():
        counts[word] = counts.get(word, 0) + 1
    return counts
''',
        "hint": "先把文本统一成小写：`words = text.lower().split()`；再遍历累加：`counts[w] = counts.get(w, 0) + 1`。",
        "tests": [
            {"name": "word_count('Hello hello world')", "kind": "expr",
             "expr": "word_count('Hello hello world')", "expected": {"hello": 2, "world": 1}},
            {"name": "word_count('') 空字符串", "kind": "expr",
             "expr": "word_count('')", "expected": {}},
            {"name": "word_count('Python python PYTHON')", "kind": "expr",
             "expr": "word_count('Python python PYTHON')", "expected": {"python": 3}},
        ],
    },
    # ---------------------------------------------------------------- Q2
    {
        "kp": KP_BASIC,
        "difficulty": "入门",
        "title": "用星号打印直角三角形",
        "description": """**任务**：实现函数 `print_triangle(n)`，在屏幕上打印 n 行直角三角形。
**要求**
- 第 1 行 1 个 `*`，第 2 行 2 个 `*` …… 第 n 行 n 个 `*`；
- 每行结束换行，**行内不要有空格**；
- 函数本身不需要返回值，打印出来即可。
**示例**（`print_triangle(4)` 的输出）
```
*
**
***
****
```
**提示**：`print('*' * i)` 就能打印 i 个星号。""",
        "starter_code": '''def print_triangle(n):
    # TODO: 用 for 循环打印 n 行
    pass
''',
        "solution": '''def print_triangle(n):
    for i in range(1, n + 1):
        print("*" * i)
''',
        "hint": "外层循环 `for i in range(1, n + 1)`，循环体里 `print('*' * i)`；注意终点要写 `n + 1` 才能打印到第 n 行。",
        "tests": [
            {"name": "print_triangle(4)", "kind": "print",
             "code": "print_triangle(4)", "expected": "*\n**\n***\n****"},
            {"name": "print_triangle(1)", "kind": "print",
             "code": "print_triangle(1)", "expected": "*"},
        ],
    },
    # ---------------------------------------------------------------- Q3
    {
        "kp": KP_CONTROL,
        "difficulty": "基础",
        "title": "FizzBuzz：条件分支综合",
        "description": """**任务**：实现函数 `fizzbuzz(n)`，返回从 1 到 n 的 FizzBuzz 结果列表。
**规则**
- 3 的倍数 → `"Fizz"`；5 的倍数 → `"Buzz"`；
- 同时是 3 和 5 的倍数 → `"FizzBuzz"`；
- 其他数字 → 该数字的**字符串**形式，例如 `"1"`、`"2"`；
- `n <= 0` 时返回空列表 `[]`。
**示例**
```python
>>> fizzbuzz(5)
['1', '2', 'Fizz', '4', 'Buzz']
```
**注意**：判断顺序很关键，应先判断 15 的倍数，再判断 3 和 5。""",
        "starter_code": '''def fizzbuzz(n):
    result = []
    # TODO: 遍历 1~n，按规则把结果追加到 result
    return result
''',
        "solution": '''def fizzbuzz(n):
    result = []
    for i in range(1, n + 1):
        if i % 15 == 0:
            result.append("FizzBuzz")
        elif i % 3 == 0:
            result.append("Fizz")
        elif i % 5 == 0:
            result.append("Buzz")
        else:
            result.append(str(i))
    return result
''',
        "hint": "先写 `if i % 15 == 0: ... elif i % 3 == 0: ... elif i % 5 == 0: ...`；普通数字记得用 `str(i)` 转成字符串。",
        "tests": [
            {"name": "fizzbuzz(5)", "kind": "expr",
             "expr": "fizzbuzz(5)", "expected": ["1", "2", "Fizz", "4", "Buzz"]},
            {"name": "fizzbuzz(15) 的最后一项", "kind": "expr",
             "expr": "fizzbuzz(15)[-1]", "expected": "FizzBuzz"},
            {"name": "fizzbuzz(0) 空列表", "kind": "expr",
             "expr": "fizzbuzz(0)", "expected": []},
        ],
    },
    # ---------------------------------------------------------------- Q4
    {
        "kp": KP_CONTROL,
        "difficulty": "基础",
        "title": "判断素数 is_prime",
        "description": """**任务**：实现函数 `is_prime(n)`，判断整数 n 是否为素数，返回 `True` / `False`。
**要求**
- 素数定义：大于 1，且只能被 1 和自身整除的整数；
- `n < 2`（包括 0、1 和负数）一律返回 `False`；
- 返回值必须是布尔值。
**示例**
```python
>>> is_prime(97)
True
>>> is_prime(1)
False
```
**提示**：从 2 试除到 `int(n ** 0.5) + 1` 就够，不需要试到 n。""",
        "starter_code": '''def is_prime(n):
    # TODO: 先处理 n < 2 的情况，再判断能否被 2 ~ sqrt(n) 整除
    pass
''',
        "solution": '''def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True
''',
        "hint": "1 不是素数，先写 `if n < 2: return False`；循环从 2 开始，`while i * i <= n` 即可。",
        "tests": [
            {"name": "is_prime(2)", "kind": "expr", "expr": "is_prime(2)", "expected": True},
            {"name": "is_prime(1) 不是素数", "kind": "expr", "expr": "is_prime(1)", "expected": False},
            {"name": "is_prime(97)", "kind": "expr", "expr": "is_prime(97)", "expected": True},
            {"name": "is_prime(100)", "kind": "expr", "expr": "is_prime(100)", "expected": False},
        ],
    },
    # ---------------------------------------------------------------- Q5
    {
        "kp": KP_FUNC,
        "difficulty": "进阶",
        "title": "斐波那契数列 fib",
        "description": """**任务**：实现函数 `fib(n)`，返回斐波那契数列的第 n 项。
**定义**
- `fib(0) = 0`，`fib(1) = 1`；
- 当 `n >= 2` 时，`fib(n) = fib(n - 1) + fib(n - 2)`；
- n 为非负整数。
**示例**
```python
>>> fib(10)
55
```
**提示**：递归写法别忘了写递归出口；循环写法用两个变量滚动更新更快。""",
        "starter_code": '''def fib(n):
    # TODO: 推荐用循环从前往后推
    pass
''',
        "solution": '''def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a
''',
        "hint": "递归写法必须有 `if n < 2: return n` 作为出口；循环写法：`a, b = 0, 1`，循环 n 次后返回 a。",
        "tests": [
            {"name": "fib(0)", "kind": "expr", "expr": "fib(0)", "expected": 0},
            {"name": "fib(1)", "kind": "expr", "expr": "fib(1)", "expected": 1},
            {"name": "fib(10)", "kind": "expr", "expr": "fib(10)", "expected": 55},
            {"name": "fib(20)", "kind": "expr", "expr": "fib(20)", "expected": 6765},
        ],
    },
    # ---------------------------------------------------------------- Q6
    {
        "kp": KP_FUNC,
        "difficulty": "基础",
        "title": "成绩统计 grade_summary",
        "description": """**任务**：实现函数 `grade_summary(scores)`，返回元组 `(最高分, 最低分, 平均分)`。
**要求**
- `scores` 是数字列表，**可能为空**；
- 平均分用浮点数表示；
- 空列表时返回 `(0, 0, 0.0)`，不能报错。
**示例**
```python
>>> grade_summary([90, 80, 100])
(100, 80, 90.0)
```
**提示**：可以用内置函数 `max()`、`min()`、`sum()`、`len()`。""",
        "starter_code": '''def grade_summary(scores):
    # TODO: 先判断空列表，再计算最高、最低、平均
    pass
''',
        "solution": '''def grade_summary(scores):
    if not scores:
        return (0, 0, 0.0)
    return (max(scores), min(scores), sum(scores) / len(scores))
''',
        "hint": "第一行就写 `if not scores: return (0, 0, 0.0)`，这样空列表才不会 `ZeroDivisionError`。",
        "tests": [
            {"name": "grade_summary([90, 80, 100])", "kind": "expr",
             "expr": "grade_summary([90, 80, 100])", "expected": [100, 80, 90.0]},
            {"name": "grade_summary([60, 60])", "kind": "expr",
             "expr": "grade_summary([60, 60])", "expected": [60, 60, 60.0]},
            {"name": "grade_summary([]) 空列表", "kind": "expr",
             "expr": "grade_summary([])", "expected": [0, 0, 0.0]},
        ],
    },
]
SEED_STUDENTS = ["张伟", "李娜", "王强"]
# (学生, 题目序号, [(是否通过, 错误类型, 反馈内容), ...])  —— 用于演示统计面板
SEED_ACTIVITY: List[Tuple[str, int, List[Tuple[int, str, str]]]] = [
    ("张伟", 1, [(0, "runtime", "TypeError: 'NoneType' object is not subscriptable（函数没有 return，返回了 None）"),
                 (1, "passed", "全部 3 个用例通过")]),
    ("张伟", 2, [(1, "passed", "全部 2 个用例通过")]),
    ("张伟", 3, [(0, "wrong_answer", "fizzbuzz(5) 期望 ['1','2','Fizz','4','Buzz']，实际 ['1','2','Fizz','4']（range 终点少写 1）"),
                 (1, "passed", "全部 3 个用例通过")]),
    ("张伟", 5, [(1, "passed", "全部 4 个用例通过")]),
    ("李娜", 1, [(0, "wrong_answer", "期望 {'hello': 2, 'world': 1}，实际 {'Hello': 1, 'hello': 1, 'world': 1}（没有统一转小写）"),
                 (1, "passed", "全部 3 个用例通过")]),
    ("李娜", 2, [(0, "syntax", "SyntaxError: expected ':'（第 3 行 for 循环少了冒号）"),
                 (0, "wrong_answer", "print_triangle(4) 只输出 3 行（range 起点写成了 1）"),
                 (1, "passed", "全部 2 个用例通过")]),
    ("李娜", 4, [(0, "wrong_answer", "is_prime(1) 期望 False，实际 True（没有排除 1）"),
                 (1, "passed", "全部 4 个用例通过")]),
    ("李娜", 6, [(0, "runtime", "ZeroDivisionError: division by zero（空列表求平均）"),
                 (1, "passed", "全部 3 个用例通过")]),
    ("王强", 3, [(0, "wrong_answer", "fizzbuzz(5) 期望 ['1','2','Fizz','4','Buzz']，实际 [1, 2, 'Fizz', 4, 'Buzz']（数字没有转成字符串）"),
                 (0, "wrong_answer", "fizzbuzz(15) 最后一项期望 FizzBuzz，实际 Fizz（判断顺序反了，先判断了 3 的倍数）"),
                 (1, "passed", "全部 3 个用例通过")]),
    ("王强", 4, [(0, "wrong_answer", "is_prime(1) 期望 False，实际 True（没有排除 1）"),
                 (1, "passed", "全部 4 个用例通过")]),
    ("王强", 5, [(0, "runtime", "RecursionError: maximum recursion depth exceeded（缺少递归出口）"),
                 (0, "wrong_answer", "fib(0) 期望 0，实际 1（边界条件写错）"),
                 (1, "passed", "全部 4 个用例通过")]),
    ("王强", 6, [(0, "runtime", "ZeroDivisionError: division by zero（空列表求平均）")]),
]
# =============================================================================
# 5. 数据库层（SQLite）
# =============================================================================
SCHEMA_SQL = """
CREATE TABLE IF NOT EXISTS questions (
    id           INTEGER PRIMARY KEY AUTOINCREMENT,
    kp           TEXT NOT NULL,
    title        TEXT NOT NULL,
    difficulty   TEXT NOT NULL DEFAULT '基础',
    description  TEXT NOT NULL,
    starter_code TEXT NOT NULL DEFAULT '',
    solution     TEXT NOT NULL DEFAULT '',
    hint         TEXT NOT NULL DEFAULT '',
    tests_json   TEXT NOT NULL,
    sort_order   INTEGER NOT NULL DEFAULT 0,
    created_at   TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS tasks (
    id           INTEGER PRIMARY KEY AUTOINCREMENT,
    title        TEXT NOT NULL,
    note         TEXT NOT NULL DEFAULT '',
    question_ids TEXT NOT NULL,
    kind         TEXT NOT NULL DEFAULT 'normal',
    is_open      INTEGER NOT NULL DEFAULT 1,
    created_at   TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS submissions (
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    student     TEXT NOT NULL,
    question_id INTEGER NOT NULL,
    task_id     INTEGER,
    code        TEXT NOT NULL DEFAULT '',
    passed      INTEGER NOT NULL DEFAULT 0,
    attempt_no  INTEGER NOT NULL DEFAULT 1,
    error_kind  TEXT NOT NULL DEFAULT 'wrong_answer',
    message     TEXT NOT NULL DEFAULT '',
    duration_ms INTEGER NOT NULL DEFAULT 0,
    created_at  TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS students (
    name       TEXT PRIMARY KEY,
    created_at TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS idx_sub_question ON submissions(question_id);
CREATE INDEX IF NOT EXISTS idx_sub_student  ON submissions(student);
"""
def now_str() -> str:
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")
def get_conn() -> sqlite3.Connection:
    conn = sqlite3.connect(str(DB_PATH), timeout=10.0)
    conn.row_factory = sqlite3.Row
    return conn
def query(sql: str, params: Sequence[Any] = ()) -> List[Dict[str, Any]]:
    """查询并返回 dict 列表。"""
    with closing(get_conn()) as conn:
        rows = conn.execute(sql, params).fetchall()
        return [dict(r) for r in rows]
def mutate(sql: str, params: Sequence[Any] = ()) -> int:
    """写入数据，返回 lastrowid。"""
    with closing(get_conn()) as conn:
        with conn:
            cur = conn.execute(sql, params)
            return int(cur.lastrowid or 0)
def seed_demo_data(conn: sqlite3.Connection) -> None:
    """写入题库、示例任务、示例学生和示例作答记录。"""
    stamp = (datetime.now() - timedelta(days=3)).strftime("%Y-%m-%d %H:%M:%S")
    for order, item in enumerate(QUESTION_SEED, start=1):
        conn.execute(
            "INSERT INTO questions (kp, title, difficulty, description, starter_code, "
            "solution, hint, tests_json, sort_order, created_at) VALUES (?,?,?,?,?,?,?,?,?,?)",
            (
                item["kp"], item["title"], item["difficulty"], item["description"],
                item["starter_code"], item["solution"], item["hint"],
                json.dumps(item["tests"], ensure_ascii=False), order, stamp,
            ),
        )
    qid_by_order = {
        int(r["sort_order"]): int(r["id"])
        for r in conn.execute("SELECT id, sort_order FROM questions")
    }
    for name in SEED_STUDENTS:
        conn.execute(
            "INSERT OR IGNORE INTO students (name, created_at) VALUES (?, ?)",
            (name, stamp),
        )
    task1_ids = [qid_by_order[i] for i in (1, 2, 3) if i in qid_by_order]
    task2_ids = [qid_by_order[i] for i in (4, 5, 6) if i in qid_by_order]
    cur = conn.execute(
        "INSERT INTO tasks (title, note, question_ids, kind, is_open, created_at) VALUES (?,?,?,?,?,?)",
        (
            "第 1 周 · 基础语法闯关",
            "本周重点：字符串与字典、for 循环与条件分支。三题都可以反复提交，提交后立刻看到评测结果。",
            json.dumps(task1_ids), "normal", 1, stamp,
        ),
    )
    task1_id = int(cur.lastrowid or 0)
    cur = conn.execute(
        "INSERT INTO tasks (title, note, question_ids, kind, is_open, created_at) VALUES (?,?,?,?,?,?)",
        (
            "第 2 周 · 函数与递归专项",
            "本周重点：函数返回值、递归出口、列表与内置函数。建议先独立完成，再对照反馈修改。",
            json.dumps(task2_ids), "normal", 1, stamp,
        ),
    )
    task2_id = int(cur.lastrowid or 0)
    base = datetime.now() - timedelta(days=2)
    tick = 0
    attempts: Dict[Tuple[str, int], int] = defaultdict(int)
    for student, order, tries in SEED_ACTIVITY:
        qid = qid_by_order.get(order)
        if not qid:
            continue
        for passed, kind, message in tries:
            attempts[(student, order)] += 1
            ts = (base + timedelta(minutes=23 * tick)).strftime("%Y-%m-%d %H:%M:%S")
            tick += 1
            conn.execute(
                "INSERT INTO submissions (student, question_id, task_id, code, passed, "
                "attempt_no, error_kind, message, duration_ms, created_at) VALUES (?,?,?,?,?,?,?,?,?,?)",
                (
                    student, qid, task1_id if order <= 3 else task2_id, "", 1 if passed else 0,
                    attempts[(student, order)], "passed" if passed else kind, message,
                    130 + 37 * tick, ts,
                ),
            )
def init_db() -> None:
    with closing(get_conn()) as conn:
        with conn:
            conn.executescript(SCHEMA_SQL)
            count = conn.execute("SELECT COUNT(*) FROM questions").fetchone()[0]
            if count == 0:
                seed_demo_data(conn)
@st.cache_resource(show_spinner=False)
def ensure_database() -> bool:
    """只在进程启动时初始化一次，避免每次交互都重复建表。"""
    init_db()
    return True
def reset_demo_data() -> None:
    with closing(get_conn()) as conn:
        with conn:
            for table in ("submissions", "tasks", "questions", "students"):
                conn.execute("DELETE FROM " + table)
            try:
                conn.execute("DELETE FROM sqlite_sequence")
            except sqlite3.OperationalError:
                pass
            seed_demo_data(conn)
# ------------------------------ 读取辅助函数 ------------------------------
def load_questions() -> List[Dict[str, Any]]:
    rows = query("SELECT * FROM questions ORDER BY sort_order, id")
    for row in rows:
        try:
            row["tests"] = json.loads(row["tests_json"])
        except (TypeError, ValueError):
            row["tests"] = []
    return rows
def load_tasks(open_only: bool = False) -> List[Dict[str, Any]]:
    sql = "SELECT * FROM tasks"
    if open_only:
        sql += " WHERE is_open = 1"
    sql += " ORDER BY id DESC"
    rows = query(sql)
    for row in rows:
        try:
            row["qids"] = [int(x) for x in json.loads(row["question_ids"])]
        except (TypeError, ValueError):
            row["qids"] = []
    return rows
def load_submissions(student: Optional[str] = None) -> List[Dict[str, Any]]:
    if student:
        return query("SELECT * FROM submissions WHERE student = ? ORDER BY id", (student,))
    return query("SELECT * FROM submissions ORDER BY id")
def question_title_map() -> Dict[int, Dict[str, Any]]:
    return {q["id"]: q for q in load_questions()}
def student_passed_map(student: str) -> Dict[int, bool]:
    rows = query(
        "SELECT question_id, MAX(passed) AS ok FROM submissions "
        "WHERE student = ? GROUP BY question_id",
        (student,),
    )
    return {int(r["question_id"]): bool(r["ok"]) for r in rows}
def best_code(student: str, question_id: int) -> str:
    rows = query(
        "SELECT code FROM submissions WHERE student = ? AND question_id = ? "
        "ORDER BY id DESC LIMIT 1",
        (student, question_id),
    )
    return rows[0]["code"] if rows else ""
def attempts_count(student: str, question_id: int) -> int:
    rows = query(
        "SELECT COUNT(*) AS c FROM submissions WHERE student = ? AND question_id = ?",
        (student, question_id),
    )
    return int(rows[0]["c"]) if rows else 0
# =============================================================================
# 6. 代码执行与判题
# =============================================================================
BLOCKED_MODULES = {
    "os", "sys", "subprocess", "socket", "shutil", "ctypes", "multiprocessing",
    "threading", "pathlib", "glob", "pickle", "marshal", "importlib", "builtins", "pty",
}
BLOCKED_CALLS = {"eval", "exec", "compile", "__import__", "open", "input"}
def check_code_safety(code: str) -> Optional[str]:
    """教学级的安全检查：只允许纯计算代码，不做文件 / 网络 / 进程操作。
    注意：这不是真正的沙箱，真实生产环境应该用容器级别的隔离。
    """
    try:
        tree = ast.parse(code)
    except (SyntaxError, ValueError):
        return None  # 语法错误交给后续流程统一提示
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BLOCKED_MODULES:
                    return f"检测到不允许使用的模块 `{alias.name}`，本题只需要编写纯计算代码。"
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in BLOCKED_MODULES:
                return f"检测到不允许使用的模块 `{node.module}`，本题只需要编写纯计算代码。"
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in BLOCKED_CALLS:
                return f"检测到不允许使用的函数 `{node.func.id}()`，请直接实现题目要求的函数。"
    return None
def _syntax_error_result(exc: SyntaxError) -> Dict[str, Any]:
    line = exc.lineno or 0
    text = (exc.text or "").strip()
    detail = f"第 {line} 行：{text}" if text else ""
    return {
        "status": "syntax",
        "message": f"第 {line} 行存在语法错误：{exc.msg}",
        "detail": detail,
        "tip": _syntax_tip(exc.msg or ""),
        "stdout": "",
        "tests": [],
        "passed": 0,
        "total": 0,
        "duration_ms": 0,
        "kind": "syntax",
    }
def _syntax_tip(msg: str) -> str:
    low = msg.lower()
    if "expected ':'" in low:
        return "`if` / `for` / `while` / `def` 语句的末尾需要冒号 `:`。"
    if "indent" in low:
        return "缩进不一致：同一层次的代码必须对齐，建议统一用 4 个空格。"
    if "unexpected eof" in low or "unterminated" in low:
        return "括号或引号没有配对，检查是否少写了 `)`、`]`、`\"` 或 `'`。"
    if "invalid syntax" in low:
        return "常见原因：中文标点（，：（））、漏写括号、`=` 与 `==` 混用。"
    return "请从上到下检查这一行附近的括号、冒号和缩进。"
def _build_tip(result: Dict[str, Any], code: str) -> str:
    status = result["status"]
    if status == "timeout":
        return "检查是否出现了死循环：`while` 的条件是否可能永远为真？`for` 的 `range` 是否写错？"
    if status == "blocked":
        return "本题只需要编写函数，不需要读写文件、启动进程或导入系统模块。"
    detail = (result.get("detail") or "") + " " + (result.get("message") or "")
    if status == "runtime":
        if "NameError" in detail:
            return "函数名或变量名拼写有误（Python 区分大小写），也可能是函数名与题目要求不一致。"
        if "RecursionError" in detail:
            return "递归缺少出口：在函数开头加上 `if n < 2: return n` 之类的终止条件。"
        if "ZeroDivisionError" in detail:
            return "除数为 0：空列表时 `len()` 为 0，记得先判断列表是否为空。"
        if "NoneType" in detail:
            return "函数返回了 None：检查是不是只 `print` 了结果，却忘记写 `return`。"
        if "IndexError" in detail:
            return "下标越界：`range(n)` 的最后一个是 `n-1`，注意边界。"
        if "TypeError" in detail and "str" in detail:
            return "字符串和数字不能直接相加，试试 f-string 或 `str()` 转换。"
        return "错误出现在函数内部，可以先在本地用几个小例子调试。"
    if status == "wrong":
        for case in result.get("tests", []):
            if case.get("error"):
                err = case["error"]
                if err.get("type") == "NameError":
                    return "有用例提示 NameError：函数名需要和题目要求完全一致（区分大小写）。"
                return f"用例 `{case.get('name')}` 执行时报错：{err.get('type')}: {err.get('msg')}。"
        for case in result.get("tests", []):
            if case.get("got") is None and not case.get("ok"):
                return "有用例拿到 None：函数是不是只打印了结果，却没有 `return` 返回值？"
        return "对照『期望』和『实际』找差异：数据类型（字符串/数字）、边界值、判断顺序都是常见坑。"
    return ""
def execute_submission(code: str, tests: List[Dict[str, Any]],
                       timeout: int = CODE_TIMEOUT) -> Dict[str, Any]:
    """在独立子进程中执行学生代码并返回统一结构的结果。"""
    blocked = check_code_safety(code)
    if blocked:
        return {
            "status": "blocked", "message": blocked,
            "tip": _build_tip({"status": "blocked", "message": blocked}, code),
            "detail": "", "stdout": "", "tests": [],
            "passed": 0, "total": len(tests), "duration_ms": 0, "kind": "blocked",
        }
    try:
        ast.parse(code)
    except SyntaxError as exc:
        return _syntax_error_result(exc)
    except (ValueError, RecursionError) as exc:
        return {
            "status": "syntax", "message": f"代码无法解析：{exc}",
            "detail": "", "tip": "请检查代码中是否包含无法识别的字符。",
            "stdout": "", "tests": [], "passed": 0, "total": len(tests),
            "duration_ms": 0, "kind": "syntax",
        }
    if not tests:
        return {
            "status": "env_error",
            "message": "本题还没有配置评测用例，请联系老师。",
            "tip": "老师补充测试用例后，重新发布任务即可。",
            "detail": "", "stdout": "", "tests": [], "passed": 0,
            "total": 0, "duration_ms": 0, "kind": "runtime",
        }
    started = time.perf_counter()
    payload: Dict[str, Any] = {}
    try:
        tmp_dir = tempfile.mkdtemp(prefix="smartlearn_")
    except OSError as exc:
        return {
            "status": "env_error",
            "message": f"判题临时目录不可用：{exc}",
            "tip": "请检查系统临时目录的权限和磁盘空间。",
            "detail": str(exc), "stdout": "", "tests": [], "passed": 0,
            "total": len(tests), "duration_ms": 0, "kind": "runtime",
        }
    try:
        runner_path = os.path.join(tmp_dir, "_runner.py")
        spec_path = os.path.join(tmp_dir, "spec.json")
        try:
            with open(runner_path, "w", encoding="utf-8") as fh:
                fh.write(RUNNER_SOURCE)
            with open(spec_path, "w", encoding="utf-8") as fh:
                json.dump({"code": code, "tests": tests}, fh, ensure_ascii=False)
        except OSError as exc:
            return {
                "status": "env_error",
                "message": f"无法写入判题临时文件：{exc}",
                "tip": "请检查系统临时目录的权限和磁盘空间。",
                "detail": str(exc), "stdout": "", "tests": [], "passed": 0,
                "total": len(tests), "duration_ms": 0, "kind": "runtime",
            }
        cmd = [sys.executable or "python", "-I", "-X", "utf8", runner_path, spec_path]
        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout,
                cwd=tmp_dir,
                env=os.environ.copy(),
            )
        except subprocess.TimeoutExpired:
            elapsed = int((time.perf_counter() - started) * 1000)
            return {
                "status": "timeout",
                "message": f"代码运行超过 {timeout} 秒仍未结束，判断为超时。",
                "tip": _build_tip({"status": "timeout"}, code),
                "detail": "常见原因：死循环、循环次数过大、递归没有出口。",
                "stdout": "", "tests": [], "passed": 0, "total": len(tests),
                "duration_ms": elapsed, "kind": "timeout",
            }
        except OSError as exc:
            return {
                "status": "env_error",
                "message": f"无法启动判题子进程：{exc}",
                "tip": "请确认 streamlit 使用的 Python 环境可以正常执行 `python` 命令。",
                "detail": str(exc), "stdout": "", "tests": [], "passed": 0,
                "total": len(tests), "duration_ms": 0, "kind": "runtime",
            }
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)
    stdout_text = proc.stdout or ""
    for line in reversed(stdout_text.splitlines()):
        if line.startswith(SENTINEL):
            try:
                payload = json.loads(line[len(SENTINEL):])
            except ValueError:
                payload = {}
            break
    if not payload:
        tail = (proc.stderr or stdout_text or "").strip()[-800:]
        return {
            "status": "env_error",
            "message": "判题程序没有返回结果，可能是本机 Python 环境异常。",
            "tip": "可以在侧边栏点击『环境自检』查看详细原因。",
            "detail": tail or "（无输出）", "stdout": stdout_text[-1000:],
            "tests": [], "passed": 0, "total": len(tests), "duration_ms": 0,
            "kind": "runtime",
        }
    elapsed = int((time.perf_counter() - started) * 1000)
    if payload.get("fatal"):
        fatal = payload["fatal"]
        return {
            "status": "env_error",
            "message": f"判题程序异常：{fatal.get('type')}: {fatal.get('msg')}",
            "tip": "请把这段信息反馈给老师。", "detail": "", "stdout": "",
            "tests": [], "passed": 0, "total": len(tests),
            "duration_ms": elapsed, "kind": "runtime",
        }
    if payload.get("syntax_error"):
        err = payload["syntax_error"]
        return {
            "status": "syntax",
            "message": f"第 {err.get('line')} 行存在语法错误：{err.get('msg')}",
            "detail": (err.get("text") or "").strip(),
            "tip": _syntax_tip(str(err.get("msg") or "")),
            "stdout": payload.get("stdout", ""), "tests": [],
            "passed": 0, "total": len(tests), "duration_ms": elapsed, "kind": "syntax",
        }
    if payload.get("runtime_error"):
        err = payload["runtime_error"]
        line = err.get("line")
        message = f"代码运行时抛出了 {err.get('type')}：{err.get('msg')}"
        if line:
            message = f"第 {line} 行" + message
        result = {
            "status": "runtime", "message": message,
            "detail": (err.get("traceback") or "").strip(),
            "stdout": payload.get("stdout", ""), "tests": [],
            "passed": 0, "total": len(tests), "duration_ms": elapsed, "kind": "runtime",
        }
        result["tip"] = _build_tip(result, code)
        return result
    cases = payload.get("tests", [])
    for index, case in enumerate(cases):
        case["expected"] = tests[index].get("expected") if index < len(tests) else None
    passed = sum(1 for case in cases if case.get("ok"))
    total = len(tests)
    failed = [case for case in cases if not case.get("ok")]
    if total and passed == total:
        result = {
            "status": "passed",
            "message": f"全部 {total} 个用例都通过了，函数返回的结果完全正确。",
            "detail": "", "tip": "", "stdout": payload.get("stdout", ""),
            "tests": cases, "passed": passed, "total": total,
            "duration_ms": elapsed, "kind": "passed",
        }
        return result
    first = failed[0] if failed else {}
    if first.get("error"):
        err = first["error"]
        message = f"用例 `{first.get('name')}` 执行报错：{err.get('type')}: {err.get('msg')}"
    else:
        message = f"有 {total - passed} 个用例没有通过，先看看第一个失败用例的『期望 / 实际』。"
    result = {
        "status": "wrong", "message": message, "detail": "",
        "stdout": payload.get("stdout", ""), "tests": cases,
        "passed": passed, "total": total, "duration_ms": elapsed,
        "kind": "runtime" if first.get("error") else "wrong_answer",
    }
    result["tip"] = _build_tip(result, code)
    return result
# =============================================================================
# 7. 统计计算
# =============================================================================
def error_signature(message: str) -> str:
    """把『（……）』这类补充说明去掉，方便把同类错误聚合到一起。"""
    text = re.sub(r"（[^）]*）", "", message or "")
    text = re.sub(r"\s+", " ", text).strip()
    return text[:56] if text else "未通过"
def compute_stats(questions: List[Dict[str, Any]],
                  submissions: List[Dict[str, Any]]) -> Dict[str, Any]:
    qids = {q["id"] for q in questions}
    grouped: Dict[int, List[Dict[str, Any]]] = {q["id"]: [] for q in questions}
    for sub in submissions:
        qid = sub["question_id"]
        if qid in qids:
            grouped[qid].append(sub)
    rows: List[Dict[str, Any]] = []
    kp_stats: Dict[str, Dict[str, int]] = {}
    total_answered = total_first = total_final = 0
    total_attempts = 0
    total_fixed = 0
    all_errors: List[Dict[str, Any]] = []
    for q in questions:
        subs = grouped[q["id"]]
        by_student: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
        for sub in subs:
            by_student[sub["student"]].append(sub)
        answered = len(by_student)
        first_pass = final_pass = fixed = 0
        attempts_sum = 0
        for _, items in by_student.items():
            items_sorted = sorted(items, key=lambda r: (r["attempt_no"], r["id"]))
            first, last = items_sorted[0], items_sorted[-1]
            attempts_sum += int(last["attempt_no"])
            if first["passed"]:
                first_pass += 1
            if last["passed"]:
                final_pass += 1
            if (not first["passed"]) and last["passed"]:
                fixed += 1
        errors = [sub for sub in subs if not sub["passed"]]
        all_errors.extend(errors)
        rows.append({
            "q": q,
            "answered": answered,
            "submissions": len(subs),
            "first_pass": first_pass,
            "final_pass": final_pass,
            "fixed": fixed,
            "avg_attempt": (attempts_sum / answered) if answered else 0.0,
            "errors": errors,
        })
        bucket = kp_stats.setdefault(q["kp"], {"answered": 0, "first": 0, "final": 0, "questions": 0})
        bucket["answered"] += answered
        bucket["first"] += first_pass
        bucket["final"] += final_pass
        bucket["questions"] += 1
        total_answered += answered
        total_first += first_pass
        total_final += final_pass
        total_attempts += attempts_sum
        total_fixed += fixed
    return {
        "rows": rows,
        "kp": kp_stats,
        "totals": {
            "answered": total_answered,
            "first_pass": total_first,
            "final_pass": total_final,
            "submissions": len(all_errors) + sum(1 for s in submissions if s["passed"] and s["question_id"] in qids),
            "avg_attempt": (total_attempts / total_answered) if total_answered else 0.0,
            "fixed": total_fixed,
            "error_kinds": Counter(s["error_kind"] for s in all_errors),
        },
    }
def typical_errors(errors: List[Dict[str, Any]], limit: int = 3) -> List[Dict[str, Any]]:
    groups: Dict[str, Dict[str, Any]] = {}
    for sub in errors:
        key = error_signature(sub["message"])
        item = groups.setdefault(key, {"count": 0, "students": [], "kind": sub["error_kind"], "sample": sub["message"]})
        item["count"] += 1
        if sub["student"] not in item["students"]:
            item["students"].append(sub["student"])
    ordered = sorted(groups.values(), key=lambda x: (-x["count"], x["sample"]))
    return ordered[:limit]
# =============================================================================
# 8. 通用 UI 组件
# =============================================================================
def html_block(markup: str) -> None:
    st.markdown(markup, unsafe_allow_html=True)
def hero(title: str, subtitle: str, tag: str = "Python 语言程序设计 · 课程大作业") -> None:
    html_block(
        f'<div class="sl-hero"><div class="tag">{esc(tag)}</div>'
        f"<h1>{esc(title)}</h1><p>{esc(subtitle)}</p></div>"
    )
def metric_card(label: str, value: str, sub: str = "", unit: str = "") -> str:
    unit_html = f"<span>{esc(unit)}</span>" if unit else ""
    return (
        f'<div class="sl-metric"><div class="l">{esc(label)}</div>'
        f'<div class="v">{esc(value)}{unit_html}</div>'
        f'<div class="s">{esc(sub)}</div></div>'
    )
def progress_bar(label: str, ratio: float, right: str = "", tone: str = "") -> str:
    ratio = max(0.0, min(1.0, ratio))
    percent = int(round(ratio * 100))
    right_text = right if right else f"{percent}%"
    cls = ("sl-fill " + tone).strip()
    return (
        f'<div class="sl-bar"><div class="head"><span>{esc(label)}</span>'
        f"<b>{esc(right_text)}</b></div>"
        f'<div class="sl-track"><div class="{cls}" style="width:{percent}%"></div></div></div>'
    )
def pill(text: str, kind: str = "") -> str:
    cls = f"sl-pill {kind}".strip()
    return f'<span class="{cls}">{esc(text)}</span>'
def pct(value: float) -> str:
    return f"{value * 100:.0f}%"
def fmt_time(value: str) -> str:
    if not value:
        return "-"
    return value[5:16] if len(value) >= 16 else value
def status_text(passed: bool) -> str:
    return "✅ 通过" if passed else "❌ 未通过"
def kp_list(questions: List[Dict[str, Any]]) -> List[str]:
    """题库里实际存在的知识点，按预设顺序排列，额外知识点附在后面。"""
    present = {q["kp"] for q in questions}
    ordered = [kp for kp in KP_ORDER if kp in present]
    return ordered + sorted(present - set(ordered))
def render_table(rows: List[Dict[str, Any]],
                 columns: Optional[List[str]] = None,
                 empty_text: str = "暂无数据") -> None:
    """用纯 HTML 渲染表格。
    st.dataframe 内部依赖 pandas，而 pandas 的 C 扩展在部分 Windows 机器上会被
    应用控制策略（Smart App Control）拦截，导致整页报错；因此这里不引入 pandas。
    """
    if not rows:
        st.caption(empty_text)
        return
    cols = columns or list(rows[0].keys())
    head = "".join(f"<th>{esc(str(c))}</th>" for c in cols)
    body = "".join(
        "<tr>" + "".join(f"<td>{esc(str(row.get(c, '')))}</td>" for c in cols) + "</tr>"
        for row in rows
    )
    html_block(
        '<div class="sl-table-wrap"><table class="sl-table">'
        f"<thead><tr>{head}</tr></thead><tbody>{body}</tbody></table></div>"
    )
# =============================================================================
# 9. 侧边栏：身份切换
# =============================================================================
NEW_STUDENT_OPTION = "＋ 新建学生"
def show_flash() -> None:
    """显示并清空一次性提示（因为 rerun 会丢掉本轮渲染的 st.success）。"""
    flash = st.session_state.pop("flash", None)
    if not flash:
        return
    kind, message = flash
    if kind == "warning":
        st.warning(message)
    elif kind == "error":
        st.error(message)
    else:
        st.success(message)
def create_student(raw_name: str) -> None:
    """按钮回调：回调先于本轮脚本执行，此时修改控件状态是允许的。"""
    clean = (raw_name or "").strip()
    if not clean:
        st.session_state["flash"] = ("warning", "请先输入姓名再创建。")
        return
    mutate("INSERT OR IGNORE INTO students (name, created_at) VALUES (?, ?)", (clean, now_str()))
    st.session_state["student"] = clean
    st.session_state["current_student"] = clean
    st.session_state["flash"] = ("success", f"已创建学生：{clean}")
def render_sidebar() -> str:
    with st.sidebar:
        html_block(
            '<div style="padding:6px 2px 14px;">'
            '<div style="font-size:20px;font-weight:800;letter-spacing:.5px;">'
            "🎓 Python 智慧学伴</div>"
            '<div style="font-size:12px;color:#a5b4fc;margin-top:4px;">'
            "SmartLearn · 课程大作业演示版</div></div>"
        )
        role = st.radio("切换身份", [ROLE_STUDENT, ROLE_TEACHER], key="role",
                        label_visibility="collapsed")
        st.divider()
        student: Optional[str] = None
        if role == ROLE_STUDENT:
            names = [r["name"] for r in query("SELECT name FROM students ORDER BY created_at, name")]
            options = names + [NEW_STUDENT_OPTION]
            remembered = st.session_state.get("student")
            # 固定 key，但在控件实例化之前把失效状态改正，避免"删了又建"后选中不存在的学生
            if st.session_state.get("current_student") not in options:
                st.session_state["current_student"] = remembered if remembered in options else options[0]
            pick = st.selectbox("当前学生", options, key="current_student")
            if pick in names:
                student = pick
                st.session_state["student"] = pick
            else:
                st.caption("首次使用请先创建一个学生身份：")
                new_name = st.text_input("姓名", key="new_student_name", max_chars=12,
                                         placeholder="例如：小明")
                st.button("创建并进入", key="btn_create_student",
                          on_click=create_student, args=(new_name,))
                student = st.session_state.get("student")
        else:
            st.markdown("**教师工作台**")
            st.caption("演示版无需登录，直接进入即可。")
        st.divider()
        with st.expander("🛠 环境自检"):
            st.caption(f"Python {sys.version.split()[0]}")
            if st.button("测试判题子进程", key="btn_selftest"):
                probe = execute_submission(
                    "def _probe():\n    return 1\n",
                    [{"name": "probe", "kind": "expr", "expr": "_probe()", "expected": 1}],
                )
                if probe["status"] == "passed":
                    st.success("判题环境正常，可以提交代码。")
                else:
                    st.error("判题环境异常：" + probe["message"])
                    if probe.get("detail"):
                        st.code(probe["detail"])
        with st.expander("⚙️ 数据管理"):
            st.caption("所有数据保存在本地 smartlearn.db 中。")
            sure = st.checkbox("我确认要清空并重建演示数据", key="reset_confirm")
            if st.button("重置演示数据", key="btn_reset", disabled=not sure):
                reset_demo_data()
                st.session_state.pop("feedback", None)
                st.session_state["flash"] = ("success", "已恢复内置示例数据。")
                st.rerun()
        st.caption("© 2026 Python 智慧学伴 · Streamlit + SQLite")
    return "student" if role == ROLE_STUDENT else "teacher"
# =============================================================================
# 10. 教师端
# =============================================================================
def render_teacher() -> None:
    hero("教师工作台", "发布任务 · 查看学情 · 定位典型错误 · 安排巩固练习", "TEACHER CONSOLE")
    questions = load_questions()
    submissions = load_submissions()
    tasks = load_tasks()
    tabs = st.tabs(["📊 学情总览", "📝 发布任务", "🔍 作答明细"])
    with tabs[0]:
        render_teacher_overview(questions, submissions)
    with tabs[1]:
        render_teacher_publish(questions, tasks)
    with tabs[2]:
        render_teacher_records(questions, submissions)
def render_teacher_overview(questions: List[Dict[str, Any]],
                            submissions: List[Dict[str, Any]]) -> None:
    st.markdown("#### 筛选范围")
    kps = kp_list(questions)
    selected_kps = st.multiselect("按知识点筛选", kps, default=kps, key="teacher_kp_filter")
    filtered_qs = [q for q in questions if q["kp"] in selected_kps]
    if not filtered_qs:
        st.info("请至少选择一个知识点。")
        return
    stats = compute_stats(filtered_qs, submissions)
    totals = stats["totals"]
    ratio_first = totals["first_pass"] / totals["answered"] if totals["answered"] else 0.0
    ratio_final = totals["final_pass"] / totals["answered"] if totals["answered"] else 0.0
    col1, col2, col3, col4 = st.columns(4, gap="medium")
    with col1:
        html_block(metric_card("提交总次数", str(totals["submissions"]),
                               f"覆盖 {len(filtered_qs)} 道题目", "次"))
    with col2:
        students = len({s["student"] for s in submissions
                        if s["question_id"] in {q["id"] for q in filtered_qs}})
        html_block(metric_card("参与学生", str(students),
                               f"人均 {totals['avg_attempt']:.1f} 次尝试", "人"))
    with col3:
        html_block(metric_card("首答正确率", pct(ratio_first),
                               f"最终提升到 {pct(ratio_final)}"))
    with col4:
        html_block(metric_card("重试后由错转对", str(totals["fixed"]),
                               f"平均尝试 {totals['avg_attempt']:.1f} 次", "人次"))
    st.markdown("")
    left, right = st.columns(2, gap="large")
    with left:
        with st.container(border=True):
            st.markdown("##### 各知识点掌握情况")
            if not stats["kp"]:
                st.caption("暂无作答数据。")
            for kp, bucket in stats["kp"].items():
                answered = bucket["answered"]
                acc = bucket["final"] / answered if answered else 0.0
                tone = "" if acc >= 0.75 else ("warn" if acc >= 0.5 else "bad")
                html_block(progress_bar(
                    f"{kp} · {bucket['questions']} 题",
                    acc,
                    f"{pct(acc)}（{bucket['final']}/{answered}）",
                    tone,
                ))
    with right:
        with st.container(border=True):
            st.markdown("##### 错误类型分布")
            kinds = totals["error_kinds"]
            total_err = sum(kinds.values())
            if total_err == 0:
                st.caption("暂时没有失败提交。")
            for kind, count in kinds.most_common():
                label = ERROR_LABELS.get(kind, kind)
                html_block(progress_bar(
                    label, count / total_err, f"{count} 次", "bad" if kind != "passed" else "",
                ))
    st.markdown("")
    with st.container(border=True):
        st.markdown("##### 每题学情明细")
        table = []
        for row in stats["rows"]:
            q = row["q"]
            answered = row["answered"]
            table.append({
                "知识点": q["kp"],
                "题目": q["title"],
                "作答人数": answered,
                "提交次数": row["submissions"],
                "首答正确率": pct(row["first_pass"] / answered) if answered else "-",
                "最终正确率": pct(row["final_pass"] / answered) if answered else "-",
                "平均尝试": f"{row['avg_attempt']:.1f} 次" if answered else "-",
                "重试后转对": row["fixed"],
            })
        render_table(table)
    st.markdown("")
    with st.container(border=True):
        st.markdown("##### 重试后的变化")
        st.caption("对比首次提交和最终提交，可以看出学生是否在反馈后真正掌握了知识点。")
        for row in stats["rows"]:
            q = row["q"]
            answered = row["answered"]
            if not answered:
                continue
            before = row["first_pass"] / answered
            after = row["final_pass"] / answered
            delta = (after - before) * 100
            delta_text = f"+{delta:.0f}" if delta >= 0 else f"{delta:.0f}"
            html_block(progress_bar(
                f"{q['title']}",
                after,
                f"首答 {pct(before)} → 最终 {pct(after)}（{delta_text} 个百分点）",
                "warn" if after < 0.6 else "",
            ))
    st.markdown("")
    with st.container(border=True):
        st.markdown("##### 典型错误")
        if not any(row["errors"] for row in stats["rows"]):
            st.caption("当前筛选范围内没有失败提交。")
        for row in stats["rows"]:
            if not row["errors"]:
                continue
            q = row["q"]
            with st.expander(f"{q['title']} · {len(row['errors'])} 次未通过"):
                for item in typical_errors(row["errors"]):
                    who = "、".join(item["students"])
                    html_block(
                        f'<div class="sl-err"><b>{esc(ERROR_LABELS.get(item["kind"], item["kind"]))}</b>'
                        f' · {item["count"]} 人次<br>{esc(item["sample"])}'
                        f'<div class="who">涉及学生：{esc(who)}</div></div>'
                    )
    st.markdown("")
    render_reinforce_panel(stats, questions)
def render_reinforce_panel(stats: Dict[str, Any], questions: List[Dict[str, Any]]) -> None:
    with st.container(border=True):
        st.markdown("##### 巩固练习推荐")
        buckets = [(kp, data) for kp, data in stats["kp"].items() if data["answered"]]
        if not buckets:
            st.caption("积累一些作答数据后，这里会自动推荐需要巩固的知识点。")
            return
        weak_kp, weak_data = min(
            buckets,
            key=lambda kv: kv[1]["final"] / kv[1]["answered"] if kv[1]["answered"] else 1.0,
        )
        acc = weak_data["final"] / weak_data["answered"] if weak_data["answered"] else 0.0
        st.markdown(
            f"当前最薄弱的知识点是 **{weak_kp}**，最终正确率仅 **{pct(acc)}**。"
            "建议针对它发布一组巩固练习。"
        )
        qids = [q["id"] for q in questions if q["kp"] == weak_kp]
        if not qids:
            st.caption("该知识点下暂时没有可用题目。")
            return
        st.caption("将包含题目：" + "、".join(q["title"] for q in questions if q["kp"] == weak_kp))
        if st.button(f"🚀 一键发布「{weak_kp}」巩固练习", type="primary", key="btn_reinforce"):
            title = f"巩固练习 · {weak_kp}（{datetime.now().strftime('%m-%d')}）"
            mutate(
                "INSERT INTO tasks (title, note, question_ids, kind, is_open, created_at) "
                "VALUES (?, ?, ?, ?, ?, ?)",
                (title, f"根据学情分析自动生成：{weak_kp} 正确率偏低，请重点练习。",
                 json.dumps(qids), "reinforce", 1, now_str()),
            )
            st.session_state["flash"] = ("success", f"已发布巩固练习：{title}，学生端刷新后即可看到。")
            st.rerun()
def render_teacher_publish(questions: List[Dict[str, Any]], tasks: List[Dict[str, Any]]) -> None:
    st.markdown("#### 发布新任务")
    st.caption("勾选题目 → 填写任务说明 → 发布。学生端会立刻看到这个任务。")
    options = [q["id"] for q in questions]
    id_to_q = {q["id"]: q for q in questions}
    def fmt(qid: int) -> str:
        q = id_to_q[qid]
        return f"【{q['kp']}】{q['title']}"
    with st.form("publish_form"):
        title = st.text_input("任务标题", value=f"课堂练习 · {datetime.now().strftime('%m-%d')}")
        picked = st.multiselect("选择题目（可多选）", options, format_func=fmt,
                                default=options[:2] if len(options) >= 2 else options)
        note = st.text_area("任务说明（学生端可见）", height=90,
                            placeholder="例如：本周重点练习函数返回值，每道题都可以反复提交。")
        submitted = st.form_submit_button("🚀 发布任务", type="primary")
    if submitted:
        if not picked:
            st.warning("请至少选择一道题目。")
        else:
            mutate(
                "INSERT INTO tasks (title, note, question_ids, kind, is_open, created_at) "
                "VALUES (?, ?, ?, ?, ?, ?)",
                (title.strip() or "未命名任务", note.strip(), json.dumps(picked), "normal", 1, now_str()),
            )
            st.session_state["flash"] = ("success", "任务发布成功，学生端刷新即可看到。")
            st.rerun()
    st.divider()
    st.markdown("#### 已发布任务")
    if not tasks:
        st.caption("还没有发布任何任务。")
        return
    for task in tasks:
        count = len(task["qids"])
        done = sum(1 for qid in task["qids"] if qid in id_to_q)
        col1, col2, col3 = st.columns([4, 1.2, 1.2])
        with col1:
            state = "进行中" if task["is_open"] else "已结束"
            kind = "巩固练习" if task["kind"] == "reinforce" else "课堂任务"
            st.markdown(f"**{task['title']}**")
            st.caption(f"{kind} · {done}/{count} 道题 · {state} · 发布于 {fmt_time(task['created_at'])}")
        with col2:
            if st.button("结束" if task["is_open"] else "重新开放", key=f"toggle_{task['id']}"):
                mutate("UPDATE tasks SET is_open = ? WHERE id = ?",
                       (0 if task["is_open"] else 1, task["id"]))
                st.session_state["flash"] = ("success", "任务状态已更新。")
                st.rerun()
        with col3:
            if st.button("删除", key=f"del_{task['id']}"):
                mutate("DELETE FROM tasks WHERE id = ?", (task["id"],))
                st.session_state["flash"] = ("success", "任务已删除。")
                st.rerun()
        st.divider()
    with st.expander("📚 题库预览与参考答案（教师可见）"):
        st.caption("学生端只能看到题目、提示和评测反馈，看不到这里的参考答案。")
        for q in questions:
            st.markdown(f"**{q['title']}** · {q['kp']} · 难度 {q['difficulty']} · "
                        f"{len(q['tests'])} 个评测用例")
            st.code(q["solution"], language="python")
def render_teacher_records(questions: List[Dict[str, Any]],
                           submissions: List[Dict[str, Any]]) -> None:
    st.markdown("#### 作答明细")
    if not submissions:
        st.info("还没有学生提交记录。")
        return
    qmap = question_title_map()
    students = sorted({s["student"] for s in submissions})
    col1, col2 = st.columns(2)
    with col1:
        pick_student = st.selectbox("学生", ["全部"] + students)
    with col2:
        titles = ["全部"] + [q["title"] for q in questions]
        pick_title = st.selectbox("题目", titles)
    rows = []
    for sub in submissions:
        q = qmap.get(sub["question_id"])
        if not q:
            continue
        if pick_student != "全部" and sub["student"] != pick_student:
            continue
        if pick_title != "全部" and q["title"] != pick_title:
            continue
        rows.append({
            "时间": fmt_time(sub["created_at"]),
            "学生": sub["student"],
            "题目": q["title"],
            "第几次提交": sub["attempt_no"],
            "结果": status_text(bool(sub["passed"])),
            "错误类型": ERROR_LABELS.get(sub["error_kind"], sub["error_kind"]),
            "耗时(ms)": sub["duration_ms"],
        })
    if rows:
        render_table(rows)
    else:
        st.info("没有符合筛选条件的作答记录。")
    recent = [s for s in submissions if s["code"]][-8:]
    if recent:
        st.markdown("##### 最近提交的代码")
        for sub in reversed(recent):
            q = qmap.get(sub["question_id"])
            label = f"{fmt_time(sub['created_at'])} · {sub['student']} · {q['title'] if q else '未知题目'}"
            with st.expander(label):
                st.code(sub["code"], language="python")
    else:
        st.caption("提示：演示数据不包含原始代码，学生在学生端提交后会记录完整代码。")
# =============================================================================
# 11. 学生端
# =============================================================================
def render_student() -> None:
    student = st.session_state.get("student")
    hero("学生端 · 任务与练习",
         f"当前学生：{student or '未选择'} · 写代码、提交、看反馈，可反复修改" if student
         else "请先在左侧选择或创建一个学生身份",
         "STUDENT WORKSPACE")
    if not student:
        st.info("👈 请在左侧侧边栏选择你的姓名，或者点击『＋ 新建学生』创建一个身份。")
        return
    tasks = load_tasks(open_only=True)
    if not tasks:
        st.info("老师还没有发布任务，稍后再来看看吧～")
        return
    tabs = st.tabs(["🎯 任务与作答", "📈 我的记录", "🧭 学习建议"])
    with tabs[0]:
        render_student_workspace(student, tasks)
    with tabs[1]:
        render_student_records(student)
    with tabs[2]:
        render_student_advice(student)
def render_student_workspace(student: str, tasks: List[Dict[str, Any]]) -> None:
    passed_map = student_passed_map(student)
    qmap = question_title_map()
    options = [t["id"] for t in tasks]
    task_map = {t["id"]: t for t in tasks}
    current = st.session_state.get("active_task")
    # 固定 key + 实例化前修正失效值：教师删除/恢复任务后不会 KeyError
    if st.session_state.get("task_picker") not in options:
        st.session_state["task_picker"] = current if current in options else options[0]
    picked = st.selectbox("选择任务", options,
                          format_func=lambda tid: task_map[tid]["title"],
                          key="task_picker")
    if picked not in task_map:
        picked = options[0]
    st.session_state["active_task"] = picked
    task = task_map[picked]
    qids = [qid for qid in task["qids"] if qid in qmap]
    done = sum(1 for qid in qids if passed_map.get(qid))
    kind = "巩固练习" if task["kind"] == "reinforce" else "课堂任务"
    html_block(
        f'<div class="sl-task"><b style="font-size:16px;">{esc(task["title"])}</b>'
        f'<div style="margin-top:6px;">{pill(kind)}{pill(f"完成 {done}/{len(qids)}", "done")}</div>'
        f'<div style="color:#475569;font-size:13.5px;line-height:1.6;">{esc(task["note"] or "")}</div></div>'
    )
    if not qids:
        st.warning("这个任务里的题目已被移除，请联系老师。")
        return
    labels = {}
    for i, qid in enumerate(qids, start=1):
        mark = "✅" if passed_map.get(qid) else "○"
        labels[qid] = f"{i}. {mark} {qmap[qid]['title']}"
    # 固定 key + 实例化前修正失效值，避免题目列表变化时选中不存在的题号
    rkey = f"qsel_{task['id']}"
    remembered = st.session_state.get("q_choice", {}).get(task["id"])
    if st.session_state.get(rkey) not in qids:
        st.session_state[rkey] = remembered if remembered in qids else qids[0]
    active = st.radio("选择题目", qids, horizontal=True,
                      format_func=lambda qid: labels[qid],
                      key=rkey, label_visibility="collapsed")
    if active not in qids:
        active = qids[0]
    st.session_state.setdefault("q_choice", {})[task["id"]] = active
    render_question(student, qmap[active], task)
def restore_starter(key: str, value: str) -> None:
    """按钮回调：在脚本重新执行前把代码框恢复成初始模板。"""
    st.session_state[key] = value
def render_question(student: str, question: Dict[str, Any], task: Dict[str, Any]) -> None:
    qid = question["id"]
    # 草稿按"学生 + 题目"隔离，切换学生不会串代码
    code_key = f"code_{student}_{qid}"
    fb_key = f"{student}:{qid}"
    if code_key not in st.session_state:
        previous = best_code(student, qid)
        st.session_state[code_key] = previous if previous.strip() else question["starter_code"]
    left, right = st.columns([0.95, 1.05], gap="large")
    with left:
        with st.container(border=True):
            st.markdown(f"#### {question['title']}")
            html_block(
                pill(question["kp"]) + pill(f"难度：{question['difficulty']}", "diff")
                + (pill("已通过", "done") if student_passed_map(student).get(qid) else "")
            )
            st.markdown(question["description"])
            with st.expander("💡 学习提示"):
                st.markdown(question["hint"])
            st.caption(f"共 {len(question['tests'])} 个自动评测用例，全部通过即判定为正确。")
    with right:
        with st.container(border=True):
            st.markdown("##### 作答代码")
            st.text_area("代码", key=code_key, height=330, label_visibility="collapsed",
                         placeholder="在这里编写你的 Python 代码…")
            col1, col2, col3 = st.columns([1.4, 1, 1])
            with col1:
                submit_clicked = st.button("🚀 提交并批改", type="primary", key=f"submit_{qid}")
            with col2:
                st.button("↺ 恢复模板", key=f"reset_{qid}",
                          on_click=restore_starter,
                          args=(code_key, question["starter_code"]))
            with col3:
                tries = attempts_count(student, qid)
                st.caption(f"已提交 {tries} 次")
            if submit_clicked:
                code_text = st.session_state.get(code_key, "")
                if not code_text.strip():
                    st.warning("代码还是空的，先写点什么再提交吧。")
                else:
                    with st.spinner("正在独立的子进程中运行你的代码…"):
                        result = execute_submission(code_text, question["tests"])
                    attempt_no = attempts_count(student, qid) + 1
                    mutate(
                        "INSERT INTO submissions (student, question_id, task_id, code, passed, "
                        "attempt_no, error_kind, message, duration_ms, created_at) VALUES (?,?,?,?,?,?,?,?,?,?)",
                        (student, qid, task["id"], code_text, 1 if result["status"] == "passed" else 0,
                         attempt_no, result["kind"], result["message"],
                         result["duration_ms"], now_str()),
                    )
                    st.session_state.setdefault("feedback", {})[fb_key] = result
                    st.rerun()
            feedback = st.session_state.get("feedback", {}).get(fb_key)
            if feedback:
                render_feedback(feedback)
def render_feedback(result: Dict[str, Any]) -> None:
    status = result["status"]
    ok = status == "passed"
    cls = "ok" if ok else "bad"
    icon = "🎉" if ok else "⚠️"
    title = FEEDBACK_TITLES.get(status, "评测结果")
    html_block(
        f'<div class="sl-fb {cls}"><div class="t">{icon} {esc(title)}</div>'
        f'<div class="d">{esc(result.get("message", ""))}</div>'
        f'<div class="m">用时 {result.get("duration_ms", 0)} ms · '
        f'通过 {result.get("passed", 0)}/{result.get("total", 0)} 个用例</div></div>'
    )
    if result.get("detail") and status in ("syntax", "runtime", "env_error"):
        with st.expander("查看详细错误信息", expanded=status != "syntax"):
            st.code(result["detail"], language="text")
    cases = result.get("tests") or []
    if cases:
        with st.expander("查看逐条评测结果", expanded=not ok):
            rows = []
            for case in cases:
                if case.get("error"):
                    actual = f"{case['error'].get('type')}: {case['error'].get('msg')}"
                elif isinstance(case.get("got"), str):
                    actual = case["got"]
                else:
                    actual = json.dumps(case.get("got"), ensure_ascii=False)
                expected = case.get("expected")
                if isinstance(expected, str):
                    expected_text = expected
                else:
                    expected_text = json.dumps(expected, ensure_ascii=False)
                rows.append({
                    "用例": case.get("name", ""),
                    "结果": "✅ 通过" if case.get("ok") else "❌ 未通过",
                    "实际输出": actual[:200],
                    "期望输出": expected_text[:200],
                })
            render_table(rows)
    if result.get("stdout"):
        with st.expander("查看程序输出（print）"):
            st.code(result["stdout"], language="text")
    if result.get("tip"):
        st.info("💡 " + result["tip"])
def render_student_records(student: str) -> None:
    st.markdown(f"#### {student} 的练习记录")
    subs = load_submissions(student)
    if not subs:
        st.info("还没有提交记录，去『任务与作答』里试试吧。")
        return
    qmap = question_title_map()
    passed_map = student_passed_map(student)
    total_q = len(qmap)
    done = sum(1 for ok in passed_map.values() if ok)
    col1, col2, col3 = st.columns(3, gap="medium")
    with col1:
        html_block(metric_card("已通过题目", f"{done}/{total_q}", "全部题库范围内", "题"))
    with col2:
        html_block(metric_card("累计提交", str(len(subs)), "含反复修改的尝试", "次"))
    with col3:
        per_q = query(
            "SELECT MAX(attempt_no) AS a FROM submissions WHERE student = ? GROUP BY question_id",
            (student,),
        )
        avg = sum(int(r["a"]) for r in per_q) / len(per_q) if per_q else 0.0
        html_block(metric_card("平均每题尝试", f"{avg:.1f}", "每题平均提交了几次才完成", "次"))
    st.markdown("")
    rows = []
    for sub in reversed(subs):
        q = qmap.get(sub["question_id"])
        rows.append({
            "时间": fmt_time(sub["created_at"]),
            "题目": q["title"] if q else "已删除的题目",
            "第几次": sub["attempt_no"],
            "结果": status_text(bool(sub["passed"])),
            "错误类型": ERROR_LABELS.get(sub["error_kind"], sub["error_kind"]),
        })
    render_table(rows)
    mine = [s for s in subs if s["code"]][-6:]
    if mine:
        st.markdown("##### 我最近提交的代码")
        for sub in reversed(mine):
            q = qmap.get(sub["question_id"])
            with st.expander(f"{fmt_time(sub['created_at'])} · {q['title'] if q else ''} · "
                             f"{status_text(bool(sub['passed']))}"):
                st.code(sub["code"], language="python")
                if sub["message"]:
                    st.caption(sub["message"])
def render_student_advice(student: str) -> None:
    st.markdown("#### 学习建议")
    questions = load_questions()
    subs = load_submissions(student)
    passed_map = student_passed_map(student)
    if not subs:
        st.info("完成几道题之后，这里会根据你的作答情况给出针对性建议。")
        return
    st.markdown("##### 知识点掌握度")
    kps = kp_list(questions)
    for kp in kps:
        qs = [q for q in questions if q["kp"] == kp]
        if not qs:
            continue
        ok = sum(1 for q in qs if passed_map.get(q["id"]))
        ratio = ok / len(qs)
        tone = "" if ratio >= 0.75 else ("warn" if ratio >= 0.5 else "bad")
        html_block(progress_bar(kp, ratio, f"{ok}/{len(qs)} 题", tone))
    weakest = None
    weakest_ratio = 1.1
    for kp in kps:
        qs = [q for q in questions if q["kp"] == kp]
        if not qs:
            continue
        ratio = sum(1 for q in qs if passed_map.get(q["id"])) / len(qs)
        if ratio < weakest_ratio:
            weakest, weakest_ratio = kp, ratio
    st.markdown("")
    with st.container(border=True):
        st.markdown("##### 下一步建议")
        if weakest is None:
            st.write("继续完成老师发布的任务吧。")
        elif weakest_ratio >= 0.999:
            st.write("🎉 你已经通过了全部题目，可以尝试给同学讲解你的思路，或者挑战更难的函数与递归题。")
        else:
            st.write(f"你在 **{weakest}** 上的完成度是 {pct(weakest_ratio)}，建议优先复习这一块。")
            todo = [q for q in questions if q["kp"] == weakest and not passed_map.get(q["id"])]
            for q in todo:
                st.markdown(f"- 待完成：**{q['title']}** —— {q['hint']}")
        error_kinds = Counter(s["error_kind"] for s in subs if not s["passed"])
        if error_kinds:
            st.markdown("")
            st.write("**你的高频问题**")
            advice_map = {
                "syntax": "语法错误居多：提交前检查每一行末尾的冒号、括号是否配对，标点要用英文半角。",
                "runtime": "运行时报错居多：先看报错最后一行，NameError 多半是名字写错，ZeroDivisionError 记得判断空列表。",
                "wrong_answer": "结果不符居多：对照『期望 / 实际』，重点检查边界值、数据类型和判断顺序。",
                "timeout": "出现过超时：检查循环条件，确保循环一定会结束。",
                "blocked": "提交过不允许的写法：本题只需要写函数，不要导入系统模块。",
            }
            for kind, count in error_kinds.most_common(3):
                st.markdown(f"- {ERROR_LABELS.get(kind, kind)} × {count} 次：{advice_map.get(kind, '')}")
    pending = [q for q in questions if not passed_map.get(q["id"])]
    if pending:
        st.markdown("")
        st.markdown("##### 题库里还没通过的题目")
        with st.container(border=True):
            for q in pending:
                st.markdown(f"- **{q['title']}**（{q['kp']} · {q['difficulty']}）")
# =============================================================================
# 12. 入口
# =============================================================================
def init_session() -> None:
    st.session_state.setdefault("role", ROLE_STUDENT)
    st.session_state.setdefault("student", None)
    st.session_state.setdefault("feedback", {})
def main() -> None:
    st.set_page_config(
        page_title="Python 智慧学伴平台",
        page_icon="🎓",
        layout="wide",
        initial_sidebar_state="expanded",
    )
    st.markdown(CSS, unsafe_allow_html=True)
    ensure_database()
    init_session()
    show_flash()
    role = render_sidebar()
    if role == "student":
        render_student()
    else:
        render_teacher()
    st.markdown("<div style='height:18px'></div>", unsafe_allow_html=True)
    st.caption("Python 智慧学伴 · 单文件 Streamlit 课程项目 · 数据保存在本地 sqlite 文件 smartlearn.db")
if __name__ == "__main__":
    main()
