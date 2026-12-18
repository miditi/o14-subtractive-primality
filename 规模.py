#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
规模.py —— 把"文件有多大"变成机器产出，而不是人手敲进 yml / 模板 / 汇报里的字面量。

问题来源：`235` 这个数字曾被写死在三个门脚本的成功提示、yml 的 step 名、PR 模板里。
补丁区 XXX 插入 10 条定理后，门全绿而提示还在说 235 —— 绿是假的绿，是"提示在撒谎"。
本脚本让它只能由源码算出来。

口径（全部用正则数行首声明，不做语义解析）：
  - 行数：O14.lean 总行数
  - 定理：^theorem 计数
  - 定义：^def 计数
  - 公理：^axiom 计数
  - sorryAx：全文 "sorryAx" 出现次数（应为 0）
  - 表：陈述/证明体/依赖图 三张 tsv 的数据行（去表头/注释）

输出同时写 规模.txt（给模板和汇报引用），并打到 stdout。
退出码：永远 0——本脚本只留痕，不判定（判定由各道门负责）。
"""

import io
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "O14.lean")
TABLES = ["陈述.tsv", "证明体.tsv", "依赖图.tsv"]


def count_decls(path, kw):
    n = 0
    for ln in io.open(path, encoding="utf-8"):
        if re.match(r"^%s\s" % kw, ln):
            n += 1
    return n


def data_rows(path):
    n = 0
    for ln in io.open(path, encoding="utf-8"):
        if not ln.strip() or ln.startswith("#"):
            continue
        n += 1
    return n


def main():
    if not os.path.exists(SRC):
        print("规模：找不到 O14.lean", file=sys.stderr)
        return 0

    lines = sum(1 for _ in io.open(SRC, encoding="utf-8"))
    thm = count_decls(SRC, "theorem")
    dfn = count_decls(SRC, "def")
    axm = count_decls(SRC, "axiom")
    src = io.open(SRC, encoding="utf-8").read()
    sorry = src.count("sorryAx")

    rows = []
    for t in TABLES:
        p = os.path.join(HERE, t)
        rows.append(data_rows(p) if os.path.exists(p) else -1)

    out = []
    out.append("O14.lean 行数\t%d" % lines)
    out.append("theorem\t%d" % thm)
    out.append("def\t%d" % dfn)
    out.append("axiom（本文件声明）\t%d" % axm)
    out.append("sorryAx\t%d" % sorry)
    for t, r in zip(TABLES, rows):
        out.append("%s 数据行\t%d" % (t, r))

    text = "\n".join(out) + "\n"
    io.open(os.path.join(HERE, "规模.txt"), "w", encoding="utf-8", newline="\n").write(text)
    sys.stdout.write(text)
    print("规模：已写入 规模.txt（本步只留痕，不判定）")
    return 0


if __name__ == "__main__":
    sys.exit(main())
