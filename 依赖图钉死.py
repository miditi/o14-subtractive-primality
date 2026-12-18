#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""依赖图钉死：从内核环境抽每条定理的常量闭包（展开后），算指纹，变一个常量就 exit 1。

为什么不用"扫证明体里的标识符"：
  1. 那样得到的是证明体的函数 —— 信息量严格小于 证明体钉死.py，多一道门不多一分保险；
  2. 宏、notation、隐式实例落下来的常量，文本里根本看不见。
所以本门走内核：`依赖图.lean` 逐条做常量闭包（`value? (allowOpaque := true)` 递归），
输出 `名字 / 闭包大小 / 排序后的滚动哈希`，这里只做对账。

本文件 O14.lean 的 `import` 行数为 0，故"文件级依赖"这一列无信息，不做。

用法：
  python3 依赖图钉死.py            # 校验（会自动跑一次 Lean，约 1 分钟）
  python3 依赖图钉死.py --update   # 重建表
  python3 依赖图钉死.py --offline  # 只对表现有表，不跑 Lean（调试用）
"""
import io
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
# 依赖图.lean 是中文名；Windows 上先复制成 ASCII 名再喂给 lean（CRT 会把中文 argv 变成 ???）
PROBE = os.path.join(HERE, "依赖图.lean")
RUN = PROBE if os.name != "nt" else os.path.join(HERE, "_depgraph.lean")
PIN = os.path.join(HERE, "依赖图.tsv")
ENV = dict(os.environ)
ENV["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + ENV.get("PATH", "")


def measure():
    if RUN != PROBE:
        import shutil
        shutil.copyfile(PROBE, RUN)
    try:
        r = subprocess.run(["lake", "env", "lean", os.path.basename(RUN)],
                           cwd=HERE, capture_output=True, encoding="utf-8", errors="replace",
                           env=ENV, timeout=1800)
    finally:
        if RUN != PROBE and os.path.exists(RUN):
            os.remove(RUN)
    rows = {}
    for ln in (r.stdout or "").splitlines():
        parts = ln.split("\t")
        if len(parts) == 3 and parts[0].startswith("O14."):
            name = parts[0][4:]
            if re.fullmatch(r"\d+", parts[1]) and re.fullmatch(r"\d+", parts[2]):
                rows[name] = (int(parts[1]), parts[2])
    if not rows:
        print("依赖图钉死失败：Lean 没吐出可解析的行")
        print((r.stdout or "")[-800:])
        print((r.stderr or "")[-800:])
    return rows


def main():
    update = "--update" in sys.argv
    offline = "--offline" in sys.argv
    cur = {} if offline else measure()
    if not offline and not cur:
        return 1

    if update:
        if offline:
            print("--update 不能与 --offline 同用")
            return 1
        with io.open(PIN, "w", encoding="utf-8", newline="\n") as f:
            f.write("# 名字\t闭包大小\t闭包指纹\n")
            for n in sorted(cur):
                f.write(f"{n}\t{cur[n][0]}\t{cur[n][1]}\n")
        print(f"依赖图已重建：{len(cur)} 条定理 → {os.path.basename(PIN)}")
        return 0

    if not os.path.exists(PIN):
        print(f"依赖图钉死失败：找不到 {os.path.basename(PIN)}，先跑 --update")
        return 1

    old = {}
    for ln in io.open(PIN, encoding="utf-8"):
        if ln.startswith("#") or not ln.strip():
            continue
        c = ln.rstrip("\n").split("\t")
        if len(c) == 3:
            old[c[0]] = (int(c[1]), c[2])

    if offline:
        print(f"离线对表：{len(old)} 行（不做漂移判定）")
        return 0

    changed = [(n, old[n], cur[n]) for n in cur if n in old and old[n] != cur[n]]
    added = [n for n in cur if n not in old]
    gone = [n for n in old if n not in cur]

    print(f"定理 {len(cur)} 条；表里 {len(old)} 条；变 {len(changed)}；新 {len(added)}；失 {len(gone)}")
    if changed or added or gone:
        if changed:
            print("\n违规：依赖闭包被改（大小/指纹不符）：")
            for n, a, b in changed[:10]:
                print(f"  {n}\t表里 {a[0]} 个/{a[1]}\t现在 {b[0]} 个/{b[1]}")
        if added:
            print("\n违规：有定理没登记进依赖图：")
            for n in added[:10]:
                print(f"  {n}")
        if gone:
            print("\n违规：表里有、环境里没有：")
            for n in gone[:10]:
                print(f"  {n}")
        return 1
    print(f"\n依赖闭包逐条一致：{len(cur)} 条定理的内核常量闭包，一个常量都没换。")
    return 0


if __name__ == "__main__":
    sys.exit(main())
