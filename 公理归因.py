#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""公理归因：把「每条带账声明各自欠哪一笔」从叙述变成表。

做三件事：
  1. 逐条测公理集（复用 审计.py 的 measure）；
  2. 对每条**带账**声明，看它的证明体里直接出现了哪些带账工具
     （omega / simp / by_cases 族 / strongRecOn / Classical.*）；
  3. 看它的证明体引用了哪些**同文件**声明，这些被引声明自己是否带账。

归因四类（都是实测出来的，不是猜的）：
  defeq    —— 证明只有 `rw [本文件某带账 def]` / `unfold` 一类动作：账在**定义/方程引理**里；
  tool     —— 自己直接用了带账工具（omega / simp / by_cases 族 / strongRecOn / Classical）；
  via      —— 引用了同文件里带账的声明：账是借来的；
  core     —— 只引核心库引理（`Nat.*` 等）：账来自本文件之外；
  eqlemma  —— 展开一个「本体零公理、但 `termination_by` 的方程引理带账」的 def：
              账不在函数里，在**内核的良基机器**里（这是 `Quot.sound` 的真身）；
  unknown  —— 一样都不沾却带账 → **归因失败，exit 1**。

输出：
  公理归因.tsv（完整表）
  stdout：三类计数 + 纯借账清单（前 20）+ 零工具零引用却有账的清单

用法： python3 公理归因.py
"""
import io, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from importlib import import_module

audit = import_module("审计")

SRC = os.path.join(HERE, "O14.lean")
OUT = os.path.join(HERE, "公理归因.tsv")

# 带账工具（decide 零公理，不计）
TOOLS = {
    "omega": r"\bomega\b",
    "simp": r"\bsimp\b",
    "by_cases": r"\bby_cases\b",
    "em": r"\b(Nat\.)?(lt_or_ge|le_or_lt|lt_trichotomy|lt_or_gt_of_ne)\b",
    "strongRecOn": r"\bstrongRecOn\b",
    "Classical": r"\bClassical\.",
}


def bodies():
    """名字 -> 证明体文本（到下一个顶层声明为止）。"""
    lines = io.open(SRC, encoding="utf-8").read().splitlines()
    starts = []
    for i, ln in enumerate(lines):
        m = re.match(r"^(theorem|def|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)", ln)
        if m:
            starts.append((i, m.group(1), m.group(2)))
    res = {}
    for k, (i, kind, name) in enumerate(starts):
        j = starts[k + 1][0] if k + 1 < len(starts) else len(lines)
        body = "\n".join(lines[i:j])
        for stop in ("\nend O14",):
            if stop in body:
                body = body.split(stop)[0]
        res[name] = (kind, body)
    return res


def main():
    aud = audit.decls()
    names = [n for _, n in aud]
    ax, txt = audit.measure(names)
    missing = [n for n in names if n not in ax]
    if missing:
        print("归因失败：有声明测不出公理集（编译错？）")
        for n in missing[:10]:
            print("  ", n)
        print(txt[-2000:])
        return 1

    bs = bodies()
    dirty = {n for n in names if ax[n]}
    kinds = {name: k for k, name in aud}
    defnames_dirty = [n for n in names if ax[n] and kinds[n] == "def"]
    wf_clean = [n for n in names if kinds[n] == "def" and not ax[n]
                and "termination_by" in bs.get(n, ("", ""))[1]]
    rows = []
    for n in names:
        kind, body = bs.get(n, ("", ""))
        hit = [t for t, p in TOOLS.items() if re.search(p, body)]
        defeq = []
        eqlem = []
        for d in wf_clean:
            if re.search(r"rw\s*\[[^\]]*\b" + re.escape(d) + r"\b", body) or \
               re.search(r"\bunfold\s+" + re.escape(d) + r"\b", body):
                eqlem.append(d)
        for d in defnames_dirty:
            if re.search(r"rw\s*\[[^\]]*\b" + re.escape(d) + r"\b", body) or \
               re.search(r"\bunfold\s+" + re.escape(d) + r"\b", body):
                defeq.append(d)
        core = re.findall(r"\b(Nat|List|Bool|Option|Prod|Fin)\.[A-Za-z_]", body)
        cited = []
        for m in names:
            if m == n:
                continue
            if re.search(r"(?<![A-Za-z0-9_'])" + re.escape(m) + r"(?![A-Za-z0-9_'])", body):
                cited.append(m)
        cited_dirty = [m for m in cited if ax[m]]
        if not ax[n]:
            attr = "clean"
        elif defeq:
            attr = "defeq"
        elif eqlem:
            attr = "eqlemma"
        elif hit:
            attr = "tool"
        elif cited_dirty:
            attr = "via"
        elif core:
            attr = "core"
        else:
            attr = "unknown"
        rows.append((n, kind, tuple(ax[n]), "+".join(hit) or "-",
                     len(cited), len(cited_dirty), attr,
                     "+".join(defeq) or "+".join(eqlem) or "-"))

    rows.sort(key=lambda r: (r[6], r[0]))
    with io.open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("# 名字\t类别\t公理集\t直接工具\t引用数\t引用里带账数\t归因\t展开的带账定义\n")
        for r in rows:
            f.write("\t".join([r[0], r[1], ",".join(r[2]) or "-", r[3],
                               str(r[4]), str(r[5]), r[6], r[7]]) + "\n")

    cnt = {}
    for r in rows:
        cnt[r[6]] = cnt.get(r[6], 0) + 1
    print(f"声明 {len(names)} 条；零公理 {cnt.get('clean',0)} 条；带账 {len(dirty)} 条")
    print(f"  归因 defeq（带账定义）: {cnt.get('defeq',0)}")
    print(f"  归因 eqlemma（良基方程引理）: {cnt.get('eqlemma',0)}")
    print(f"  归因 tool （自有工具） : {cnt.get('tool',0)}")
    print(f"  归因 via  （借本文件） : {cnt.get('via',0)}")
    print(f"  归因 core （借核心库） : {cnt.get('core',0)}")
    print(f"  归因 unknown（说不出） : {cnt.get('unknown',0)}")
    via = [r[0] for r in rows if r[6] == "via"]
    unk = [r[0] for r in rows if r[6] == "unknown"]
    if via:
        print(f"\n纯借账（自身零工具，账全来自引理）前 20 / 共 {len(via)}：")
        for n in via[:20]:
            print("  ", n)
    if unk:
        print(f"\n归因失败：以下带账声明说不出账从哪来（exit 1）：")
        for n in unk:
            print("  ", n, ax[n])
        return 1
    print(f"\n归因通过：{len(dirty)} 条带账声明，每一条都能指名来源。")
    print(f"表：{os.path.basename(OUT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
