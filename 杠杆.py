#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""公理杠杆：不算"能不能清"，只算"先清哪个"。

输入：193 条带账声明 + 归因五类。
输出：
  1. 自有账集合 S（tool / defeq / eqlemma / core）与纯借账集合 V（via）；
  2. V 的依赖深度：V 里的声明如果引用了另一个 V，就多一层；
  3. 判定：把 S 全部清掉之后，V 是否全部自动归零（含环检测）；
  4. 反向杠杆：每条 s ∈ S 直接/间接支撑多少条 V —— 排序。

输出表：杠杆.tsv（名字 类别 自有账类别 直接支撑 传递支撑 深度）
"""
import io, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from importlib import import_module

audit = import_module("审计")
attr = import_module("公理归因")

SRC = os.path.join(HERE, "O14.lean")
OUT = os.path.join(HERE, "杠杆.tsv")


def main():
    ds = audit.decls()
    names = [n for _, n in ds]
    kinds = {name: k for k, name in ds}
    ax, txt = audit.measure(names)
    if any(n not in ax for n in names):
        print("杠杆失败：有声明测不出公理集")
        return 1

    bs = attr.bodies()
    dirty = [n for n in names if ax[n]]
    dset = set(dirty)
    wf_clean = [n for n in names if kinds[n] == "def" and not ax[n]
                and "termination_by" in bs.get(n, ("", ""))[1]]

    cites = {}
    for n in names:
        body = bs.get(n, ("", ""))[1]
        cs = []
        for m in names:
            if m == n:
                continue
            if re.search(r"(?<![A-Za-z0-9_'])" + re.escape(m) + r"(?![A-Za-z0-9_'])", body):
                cs.append(m)
        cites[n] = cs

    owns = {}
    for n in dirty:
        body = bs.get(n, ("", ""))[1]
        hit = [t for t, p in attr.TOOLS.items() if re.search(p, body)]
        eq = [d for d in wf_clean
              if re.search(r"rw\s*\[[^\]]*\b" + re.escape(d) + r"\b", body)
              or re.search(r"\bunfold\s+" + re.escape(d) + r"\b", body)]
        dq = [d for d in dirty if kinds[d] == "def"
              and (re.search(r"rw\s*\[[^\]]*\b" + re.escape(d) + r"\b", body)
                   or re.search(r"\bunfold\s+" + re.escape(d) + r"\b", body))]
        sub_dirty = [m for m in cites[n] if m in dset]
        if dq:
            owns[n] = "defeq"
        elif eq:
            owns[n] = "eqlemma"
        elif hit:
            owns[n] = "tool"
        elif not sub_dirty:
            owns[n] = "core"
        else:
            owns[n] = None

    S = [n for n in dirty if owns[n]]
    V = [n for n in dirty if not owns[n]]

    # V 的深度（只看引用 V 的边）；同时检测环
    depth = {}
    busy = set()

    def d_of(n):
        if n in depth:
            return depth[n]
        if n in owns:
            return 0
        if n in busy:
            depth[n] = -1          # 环
            return -1
        busy.add(n)
        edges = [m for m in cites[n] if m in dset and m not in owns]
        d = 0 if not edges else 1 + max(d_of(m) for m in edges)
        busy.discard(n)
        depth[n] = d
        return d

    for v in V:
        d_of(v)

    cyclic = [v for v in V if depth.get(v, 0) < 0]

    # 反向杠杆：s 的直接支撑（cite s 的 V）与传递支撑
    direct = {s: 0 for s in S}
    for v in V:
        for m in cites[v]:
            if m in direct:
                direct[m] += 1

    reach = {s: set() for s in S}
    for s in S:
        stack, seen = [s], set()
        while stack:
            cur = stack.pop()
            for v in V:
                if cur in cites[v] and v not in seen:
                    seen.add(v)
                    stack.append(v)
        reach[s] = seen

    # 自校验：本脚本重算的归因，必须与 公理归因.tsv 逐行一致（两份工具口径漂移 → exit 1）
    reg = {}
    for ln in io.open(os.path.join(HERE, "公理归因.tsv"), encoding="utf-8"):
        if ln.startswith("#") or not ln.strip():
            continue
        c = ln.rstrip("\n").split("\t")
        if len(c) >= 7:
            reg[c[0]] = c[6]
    mine = {n: (owns[n] if owns[n] else "via") for n in dirty}
    drift = [(n, reg.get(n, "<缺行>"), mine[n]) for n in dirty if reg.get(n) != mine[n]]
    extra = [n for n in dirty if n not in reg]
    if drift or extra:
        print(f"杠杆失败：公理归因.tsv 有 {len(reg)} 行，实测带账 {len(dirty)} 条，对不上")
        print("  漂移（名字 / 表里 / 重算）：")
        for n, a, b in drift[:10]:
            print(f"    {n}\t{a}\t{b}")
        for n in extra[:5]:
            print(f"    多余行 {n}")
        return 1

    rows = [(s, kinds[s], owns[s], direct[s], len(reach[s]), 0) for s in S]
    rows += [(v, kinds[v], "via", 0, 0, depth.get(v, 0)) for v in V]
    rows.sort(key=lambda r: (-r[4], -r[3], r[0]))

    with io.open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("# 名字\t类别\t自有账类别\t直接支撑\t传递支撑\t深度\n")
        for r in rows:
            f.write("\t".join(map(str, r)) + "\n")

    print(f"带账 {len(dirty)} = 自有账 {len(S)} + 纯借账 {len(V)}")
    cnt = {}
    for n in S:
        cnt[owns[n]] = cnt.get(owns[n], 0) + 1
    print("  自有账构成：" + "，".join(f"{k} {v}" for k, v in sorted(cnt.items())))
    if V:
        dmax = max(depth.get(v, 0) for v in V)
        hist = {}
        for v in V:
            hist[depth.get(v, 0)] = hist.get(depth.get(v, 0), 0) + 1
        print("  纯借账层级：" + "，".join(f"{k} 层 {v} 条" for k, v in sorted(hist.items())))
        print(f"  最深 {dmax} 层")
    if cyclic:
        print(f"\n⚠ 发现环：{cyclic} —— 清账会绕回自己，必须人工看。")
        return 1
    print(f"\n判定：清掉这 {len(S)} 条自有账，{len(V)} 条纯借账全部自动归零 → 触及面从 {len(dirty)} 降到 {len(S)}。")

    # 真叶子：自己有账、且不引用任何带账声明 —— 只能在这里动手
    leaves = [s for s in S if not [m for m in cites[s] if m in dset]]
    lc = {}
    for s in leaves:
        lc[owns[s]] = lc.get(owns[s], 0) + 1
    print(f"\n真叶子 {len(leaves)} 条（不借任何人，只能自己动）："
          + "，".join(f"{k} {v}" for k, v in sorted(lc.items())))
    for s in sorted(leaves, key=lambda x: -len(reach[x]))[:12]:
        print(f"  叶子 {s}\t{owns[s]}\t传递 {len(reach[s])}")
    print("\n反向杠杆前 10（清它一条，能带下多少条）：")
    for r in rows[:10]:
        if r[2] == "via":
            continue
        print(f"  {r[0]}\t{r[2]}\t直接 {r[3]}\t传递 {r[4]}")
    print(f"\n表：{os.path.basename(OUT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
