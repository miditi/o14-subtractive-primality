#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""陈述钉死：把每条定理的签名文本钉成指纹 —— proofcheck P4 的全量版。

P4 只对 claim.json 里那一条比陈述；这里对 O14.lean 里**每一条**定理都比，
而且比的是"签名原文归一化后的 sha256"，改一个字符就变。

做三件事：
  1. 扫 ^theorem，取签名文本（到第一个 `:=` / 行首 `|` / `where` 为止），空白归一；
  2. 与 陈述.tsv 逐条比对指纹：变了 / 新定理没登记 / 登记了但文件里没了 → 全部 exit 1；
  3. --update 重建表（只在你知道自己在改陈述时用）。

用法：
  python3 陈述钉死.py            # 校验（CI 用这个）
  python3 陈述钉死.py --update   # 重建指纹表
"""
import hashlib
import io
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "O14.lean")
PIN = os.path.join(HERE, "陈述.tsv")


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def sigs():
    text = io.open(SRC, encoding="utf-8").read()
    out = []
    for m in re.finditer(r"(?m)^theorem\s+([A-Za-z_][A-Za-z0-9_']*)", text):
        name = m.group(1)
        rest = text[m.start():]
        cut = None
        for pat in (r":=", r"\n\s*\|", r"\bwhere\b"):
            mm = re.search(pat, rest)
            if mm and (cut is None or mm.start() < cut):
                cut = mm.start()
        sig = norm(rest[:cut] if cut is not None else rest[:400])
        out.append((name, hashlib.sha256(sig.encode("utf-8")).hexdigest()[:12], sig))
    return out


def main():
    update = "--update" in sys.argv
    cur = sigs()
    if update:
        with io.open(PIN, "w", encoding="utf-8", newline="\n") as f:
            f.write("# 名字\t指纹\tsignature（归一化后前 120 字）\n")
            for n, h, s in cur:
                f.write(f"{n}\t{h}\t{s[:120]}\n")
        print(f"陈述指纹表已重建：{len(cur)} 条 → {os.path.basename(PIN)}")
        return 0

    if not os.path.exists(PIN):
        print(f"陈述钉死失败：找不到 {os.path.basename(PIN)}，先跑 --update")
        return 1

    old = {}
    for ln in io.open(PIN, encoding="utf-8"):
        if ln.startswith("#") or not ln.strip():
            continue
        c = ln.rstrip("\n").split("\t")
        if len(c) >= 2:
            old[c[0]] = c[1]

    base = {n: h for n, h, _ in cur}
    changed = [(n, old[n], base[n]) for n in base if n in old and old[n] != base[n]]
    added = [n for n in base if n not in old]
    gone = [n for n in old if n not in base]

    print(f"定理 {len(base)} 条；表里 {len(old)} 条；变 {len(changed)}；新 {len(added)}；失 {len(gone)}")
    if changed or added or gone:
        if changed:
            print("\n违规：陈述被改（指纹不符）——"
                  "改了陈述就必须让它进白名单流程，不能悄悄改：")
            for n, a, b in changed[:10]:
                print(f"  {n}\t表里 {a}\t现在 {b}")
        if added:
            print("\n违规：有定理没登记进陈述表（新定理要先 --update 并接受审阅）：")
            for n in added[:10]:
                print(f"  {n}")
        if gone:
            print("\n违规：表里有、文件里没有（删定理也要同步）：")
            for n in gone[:10]:
                print(f"  {n}")
        return 1
    print(f"\n陈述逐条一致：{len(base)} 条签名文本，一个字符都没动。")
    return 0


if __name__ == "__main__":
    sys.exit(main())
