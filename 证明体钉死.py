#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""证明体钉死：每条定理的证明体文本算指纹，悄悄换证法就 exit 1。

与"陈述钉死"分工：
  陈述钉死 —— 锁签名（证的是什么）；
  证明体钉死 —— 锁证明体（怎么证的）。
只锁签名的话，`by decide` 悄换成 `by native_decide` 不会报警；本门堵这一格。

边界（写死，不 pretend）：
  - 只看源码文本，不看宏展开后的核心项；展开后的依赖由 依赖图钉死.py 管；
  - 同时改源码和 证明体.tsv 的人，本门会绿（同白名单的结构性盲区，靠 diff 复审）。

用法：
  python3 证明体钉死.py            # 校验
  python3 证明体钉死.py --update   # 重建表
"""
import hashlib
import io
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "O14.lean")
PIN = os.path.join(HERE, "证明体.tsv")

# 顶层边界：证明体到下一个顶层声明/命令为止
BOUND = re.compile(
    r"(?m)^(theorem|lemma|def|abbrev|instance|structure|inductive|example|"
    r"end|namespace|section|open|variable|set_option|#|@\[)"
)


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def bodies():
    text = io.open(SRC, encoding="utf-8").read()
    heads = list(re.finditer(r"(?m)^theorem\s+([A-Za-z_][A-Za-z0-9_']*)", text))
    out = []
    for k, m in enumerate(heads):
        name = m.group(1)
        rest = text[m.start():]
        cut = re.search(r":=", rest)
        if not cut:
            body = ""
        else:
            after = rest[cut.end():]
            b = BOUND.search(after)
            body = after[: b.start()] if b else after
        nb = norm(body)
        out.append((name, hashlib.sha256(nb.encode("utf-8")).hexdigest()[:12], nb))
    return out


def main():
    update = "--update" in sys.argv
    cur = bodies()
    if update:
        with io.open(PIN, "w", encoding="utf-8", newline="\n") as f:
            f.write("# 名字\t指纹\t证明体（归一化后前 100 字）\n")
            for n, h, b in cur:
                f.write(f"{n}\t{h}\t{b[:100]}\n")
        print(f"证明体指纹表已重建：{len(cur)} 条 → {os.path.basename(PIN)}")
        return 0

    if not os.path.exists(PIN):
        print(f"证明体钉死失败：找不到 {os.path.basename(PIN)}，先跑 --update")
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
            print("\n违规：证明体被改（指纹不符）：")
            for n, a, b in changed[:10]:
                print(f"  {n}\t表里 {a}\t现在 {b}")
        if added:
            print("\n违规：有定理没登记进证明体表：")
            for n in added[:10]:
                print(f"  {n}")
        if gone:
            print("\n违规：表里有、文件里没有：")
            for n in gone[:10]:
                print(f"  {n}")
        return 1
    print(f"\n证明体逐条一致：{len(cur)} 条证明体文本，一个字符都没动。")
    return 0


if __name__ == "__main__":
    sys.exit(main())
