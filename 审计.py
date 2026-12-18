#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""公理审计：把"公理边界"从叙述变成 exit code。

做三件事：
  1. 扫 O14.lean 里全部 theorem / def 名字，生成探针，逐条 #print axioms；
  2. 与 公理白名单.tsv 对账：白名单外出现带公理声明 → 违规 → exit 1；
     白名单内某条比实测宽（登记比实测松）→ 违规 → exit 1（收紧也要机器逼着做）；
  3. 顺带查 sorryAx。

用法：
  python3 审计.py            # 审计（CI 用这个）
  python3 审计.py --update   # 用当前实测重建白名单（只在你知道自己在放宽时用）
"""
import io, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "O14.lean")
WL = os.path.join(HERE, "公理白名单.tsv")
# 探针文件名在 Windows 上必须是纯 ASCII：Windows 的 CRT 把 argv 按当前 ANSI 代码页
# 交给子进程，中文文件名传进 lean 会变成 _??????.lean，报"文件不存在"。
PROBE = os.path.join(HERE, "_审计探针.lean" if os.name != "nt" else "_probe_audit.lean")
ENV = dict(os.environ)
ENV["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + ENV.get("PATH", "")


def decls():
    out = []
    for ln in io.open(SRC, encoding="utf-8"):
        m = re.match(r"^(theorem|def|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)", ln)
        if m:
            out.append((m.group(1), m.group(2)))
    return out


def measure(names):
    io.open(PROBE, "w", encoding="utf-8", newline="\n").write(
        "import O14\n" + "".join(f"#print axioms O14.{n}\n" for n in names)
    )
    r = subprocess.run(["lake", "env", "lean", os.path.basename(PROBE)],
                       cwd=HERE, env=ENV, capture_output=True, encoding="utf-8", errors="replace", timeout=1800)
    txt = r.stdout + r.stderr
    res = {}
    for ln in txt.splitlines():
        m = re.match(r"'O14\.([A-Za-z0-9_']+)' (does not depend|depends on axioms: \[(.*)\])", ln)
        if m:
            res[m.group(1)] = () if m.group(2) == "does not depend" else tuple(
                a.strip() for a in m.group(3).split(","))
    return res, txt



def strip_comments(text):
    """去掉 -- 行尾注释与 /- -/ 块注释，剩下的才算代码。"""
    out = []
    depth = 0
    for ln in text.splitlines():
        buf, i = [], 0
        while i < len(ln):
            if depth == 0 and ln.startswith("--", i):
                break
            if ln.startswith("/-", i):
                depth += 1; i += 2; continue
            if depth and ln.startswith("-/", i):
                depth -= 1; i += 2; continue
            if depth == 0:
                buf.append(ln[i])
            i += 1
        out.append("".join(buf))
    return "\n".join(out)


def static_rules():
    """两条静态规则（借 proofcheck 的口径，逐字对齐）：
       P7 NO-CUSTOM-AXIOM-DECL —— 源码里不许出现 axiom 声明；
       P2 NO-NATIVE-DECIDE     —— 不许 native_decide / Lean.trustCompiler / @[implemented_by]。
    放在最前面：不看 olean，不靠内核，纯文本，先挡。"""
    code = strip_comments(io.open(SRC, encoding="utf-8").read()).splitlines()
    axi = [(i, ln.strip()) for i, ln in enumerate(code, 1)
           if re.match(r"\s*(unsafe\s+)?axiom\s", ln)]
    risky = []
    for i, ln in enumerate(code, 1):
        for tok in ("native_decide", "Lean.trustCompiler", "implemented_by"):
            if tok in ln:
                risky.append((i, tok, ln.strip()))
    print(f"P2 命中 {len(risky)}（native_decide/trustCompiler/implemented_by）；P7 自造 axiom 声明 {len(axi)}")
    if axi:
        print("\n违规（P7 NO-CUSTOM-AXIOM-DECL）：源码里有自造 axiom 声明：")
        for i, t in axi[:5]:
            print(f"  O14.lean:{i}: {t}")
        return 1
    if risky:
        print("\n违规（P2 NO-NATIVE-DECIDE）：出现疑似绕过内核的记号：")
        for i, tok, t in risky[:5]:
            print(f"  O14.lean:{i}: {tok} ← {t}")
        return 1
    return 0


def main():
    update = "--update" in sys.argv
    e = static_rules()
    if e:
        return e
    ds = decls()
    names = [n for _, n in ds]
    kinds = {n: k for k, n in ds}
    res, txt = measure(names)
    missing = [n for n in names if n not in res]
    if missing:
        print("审计失败：以下声明没能测出公理集（编译错？）")
        for n in missing[:10]:
            print("  ", n)
        print(txt[-3000:])
        return 1

    sorry = len(re.findall(r"sorryAx", io.open(SRC, encoding="utf-8").read()))
    dirty = {n: res[n] for n in names if res[n]}

    if update:
        with io.open(WL, "w", encoding="utf-8", newline="\n") as f:
            f.write("# 名字\t类别\t允许的公理集（逗号分隔，空=必须零公理）\n")
            for n in sorted(dirty):
                f.write(f"{n}\t{kinds[n]}\t{','.join(dirty[n])}\n")
        print(f"白名单已重建：{len(dirty)} 条带账声明 → {os.path.basename(WL)}")
        return 0

    allow = {}
    if os.path.exists(WL):
        for ln in io.open(WL, encoding="utf-8"):
            if ln.startswith("#") or not ln.strip():
                continue
            p = ln.rstrip("\n").split("\t")
            if len(p) >= 3:
                allow[p[0]] = tuple(x for x in p[2].split(",") if x)

    viol = [n for n in dirty if n not in allow]
    tighter = [n for n in allow if n in res and len(res[n]) < len(allow[n])]
    clean_def = sum(1 for n in names if kinds[n] == "def" and not res[n])
    total_def = sum(1 for n in names if kinds[n] == "def")
    clean_thm = sum(1 for n in names if kinds[n] != "def" and not res[n])
    total_thm = sum(1 for n in names if kinds[n] != "def")

    print(f"声明总数 {len(names)}（def {total_def} / theorem {total_thm}）")
    print(f"零公理：def {clean_def}/{total_def}，theorem {clean_thm}/{total_thm}")
    print(f"带账：{len(dirty)} 条；白名单已登记 {len(allow)} 条")
    print(f"sorryAx 计数：{sorry}")
    if tighter:
        print("\n可收紧（白名单比实测宽，建议 --update）：")
        for n in tighter:
            print(f"  {n}: 白名单 {allow[n]} → 实测 {res[n]}")
    if viol:
        print("\n违规：以下声明带公理但不在白名单（要么清，要么显式登记）：")
        for n in viol:
            print(f"  {n}\t{kinds[n]}\t{','.join(res[n])}")
        return 1
    if sorry:
        print("\n违规：出现 sorryAx。")
        return 1
    if tighter:
        print("\n违规：白名单登记得比实测宽（等于手工放宽口子）。跑 --update 收紧后再提交。")
        return 1
    print("\n审计通过。")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    finally:
        if os.path.exists(PROBE):
            os.remove(PROBE)
