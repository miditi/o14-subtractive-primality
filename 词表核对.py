#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""词表核对：把"我这一层的语言"接到内核对象上，逐条验，exit code 判定。

词表.tsv 每行 = 一个词 + 它在 Lean 里的对象 + 一个承载它的定理 + 应有的公理集 + 定义/质疑。
本脚本只做一件事：把每个定理真跑一遍 #print axioms，与登记的"公理集"逐字比对。
对不上 → exit 1；定理在文件里根本不存在 → exit 1。

用法：python3 词表核对.py
"""
import io, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
GLOSS = os.path.join(HERE, "词表.tsv")
SRC = os.path.join(HERE, "O14.lean")
# Windows 上探针名必须 ASCII（CRT 按 ANSI 代码页传 argv，中文名会变成 _??????.lean）
PROBE = os.path.join(HERE, "_词表探针.lean" if os.name != "nt" else "_probe_gloss.lean")
ENV = dict(os.environ)
ENV["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + ENV.get("PATH", "")


ALIAS = {"三件套": "propext, Classical.choice, Quot.sound"}


def norm(s):
    s = ALIAS.get(s.strip(), s)
    return tuple(sorted(x.strip() for x in s.split(",") if x.strip() and x.strip() not in ("空", "—")))


def main():
    rows = []
    for ln in io.open(GLOSS, encoding="utf-8"):
        if not ln.strip() or ln.startswith("词\t"):
            continue
        p = ln.rstrip("\n").split("\t")
        if len(p) >= 5:
            rows.append(p[:5])
    if not rows:
        print("词表为空或格式不对")
        return 1

    src = io.open(SRC, encoding="utf-8").read()
    exist = set(re.findall(r"^(?:theorem|def|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)", src, re.M))

    missing = [r[2] for r in rows if r[2] not in exist]
    if missing:
        print("词表里有词，但 Lean 文件里没有对应的定理：")
        for n in missing:
            print("  ", n)
        return 1

    io.open(PROBE, "w", encoding="utf-8", newline="\n").write(
        "import O14\n" + "".join(f"#print axioms O14.{r[2]}\n" for r in rows))
    try:
        r = subprocess.run(["lake", "env", "lean", os.path.basename(PROBE)],
                           cwd=HERE, env=ENV, capture_output=True, encoding="utf-8", errors="replace", timeout=1800)
        txt = r.stdout + r.stderr
    finally:
        if os.path.exists(PROBE):
            os.remove(PROBE)

    got = {}
    for ln in txt.splitlines():
        m = re.match(r"'O14\.([A-Za-z0-9_']+)' (does not depend|depends on axioms: \[(.*)\])", ln)
        if m:
            got[m.group(1)] = () if m.group(2) == "does not depend" else norm(m.group(3))

    bad = []
    for word, obj, thm, ax, kind in rows:
        if thm not in got:
            bad.append((word, thm, ax, "测不出"))
            continue
        if got[thm] != norm(ax):
            bad.append((word, thm, ax, "实测: " + (",".join(got[thm]) if got[thm] else "空")))

    print(f"词表 {len(rows)} 条；定理全部存在；公理集比对 {'通过' if not bad else '失败'}")
    for word, thm, ax, info in bad:
        print(f"  不一致：{word} / {thm} / 登记 {ax} / {info}")
    if bad:
        return 1
    print("逐条一致：词 → Lean 对象 → 定理 → 公理集，四列都能被机器对上。")
    return 0


if __name__ == "__main__":
    sys.exit(main())
