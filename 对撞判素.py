#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
对撞判素.py —— O14 的"独立实现对撞"：用一份 Python 纯减法实现，去对 Lean 内核算出的同一批值。

为什么需要它
------------
到目前为止，`isPrimeS` / `pairsFrom` 的正确性只有 Lean 自己说了算：
七道门保证了"源码是那一份"、"公理集是那一集"、"闭包是那个闭包"，
但没有一条独立的实现说过"我算出来的数跟你一样"。
一旦 Lean 的 `Nat.sub` 语义理解错了、或者某个递归写歪了，门全绿，值全错，也不会有人发现。
（O12 早就有双引擎互钉：g++ vs node eval，60/60；O14 一直没有。这里补上。）

做法
----
1. 本脚本用**只减不乘除**的方式重写三个函数（`subCntS` / `dvdS` / `isPrimeS` / `pairsFrom`），
   与 Lean 定义逐条对齐（含"域外 n<3 一律 false"和 `p ≥ 2`、`p ≤ n` 的边界）；
2. 生成一个 ASCII 文件名的 Lean 探针 `_xcheck.lean`，让内核自己 `#eval` 同一批点；
3. 逐点比对，任何一点不一致 → exit 1 并打印该点。

用法
----
  python 对撞判素.py            # 默认 n = 3..60，另加 76 / 77 / 79 三个紧点
  python 对撞判素.py --max 120  # 扩到 3..120
退出码：0 = 逐点一致；1 = 有分歧；2 = Lean 侧跑不起来
"""

import io
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PROBE = os.path.join(HERE, "_xcheck.lean")
EXTRA = [76, 77, 79]          # 77 是命题起点，79 是紧点（5 对），76 是它的对照（4 对）
INJECT = "--注入错误" in sys.argv   # 负样本：故意把域边界写错一格，必须被抓到


# ---------- Python 侧：只减不乘除的实现 ----------

def sub_cnt(m, n):
    """subCntS m n：从 n 里反复减 m，数能减几次（不出现 // 和 %）。"""
    c = 0
    r = n
    while r >= m and m != 0:
        r -= m
        c += 1
    return c


def dvd(m, n):
    """dvdS m n：数出来的商乘回去是否恰好等于 n。"""
    return sub_cnt(m, n) * m == n


def is_prime_s(n):
    """isPrimeS n：域外（n < 3）一律 false；偶数先斩；再试 3,5,7… 到 m*m > n。"""
    if n < (4 if INJECT else 3):
        return False
    if dvd(2, n):
        return False
    m = 3
    while True:
        if m * m > n:
            return True
        if dvd(m, n):
            return False
        m += 2


def pairs_from(n, p=2):
    """pairsFrom n 2 n：p 从 2 数到 n，p 与 2n-p 都判素则计 1。"""
    c = 0
    while p <= n:
        if is_prime_s(p) and is_prime_s(2 * n - p):
            c += 1
        p += 1
    return c


# ---------- Lean 侧 ----------

def write_probe(points):
    src = """-- 由 对撞判素.py 自动生成，勿手改；用完即删（ASCII 名，避免 Windows ANSI argv 问题）
import O14
open O14

#eval List.map (fun n => (isPrimeS n, pairsFrom n 2 n)) [%s]
""" % ", ".join(str(n) for n in points)
    io.open(PROBE, "w", encoding="utf-8", newline="\n").write(src)


def run_lean():
    env = dict(os.environ)
    env["PATH"] = os.path.join(os.path.expanduser("~"), ".elan", "bin") + os.pathsep + env.get("PATH", "")
    env["PYTHONIOENCODING"] = "utf-8"
    p = subprocess.run(["lake", "env", "lean", "_xcheck.lean"], cwd=HERE,
                       capture_output=True, env=env)
    out = (p.stdout + p.stderr).decode("utf-8", "replace")
    return p.returncode, out


def parse(out):
    """从 `[(true, 0), (false, 1), ...]` 里取 (bool, nat) 序列。"""
    pairs = re.findall(r"\((true|false),\s*(\d+)\)", out)
    return [(t == "true", int(v)) for t, v in pairs]


def main(argv):
    hi = 60
    if "--max" in argv:
        hi = int(argv[argv.index("--max") + 1])
    points = list(range(3, hi + 1)) + EXTRA
    points = sorted(set(points))

    write_probe(points)
    rc, out = run_lean()
    if rc != 0:
        print("Lean 侧跑不起来（exit %d）：" % rc)
        print(out[-1500:])
        return 2

    lean_vals = parse(out)
    py_vals = [(is_prime_s(n), pairs_from(n, 2)) for n in points]

    if len(lean_vals) != len(points):
        print("解析不到足够结果：要 %d 点，拿到 %d 点" % (len(points), len(lean_vals)))
        print(out[-800:])
        return 2

    bad = [(n, a, b) for n, a, b in zip(points, py_vals, lean_vals) if a != b]
    print("对撞点：%d 个（n = %d..%d，另加 %s）" % (len(points), points[0], hi, EXTRA))
    print("口径：n<3 一律 false（域外）；pairsFrom 数的是 p ∈ [2, n] 且 p 与 2n-p 都判素")
    if bad:
        print("\n分歧 %d 处（前 10）：" % len(bad))
        for n, a, b in bad[:10]:
            print("  n=%-4d python(isPrimeS=%s, pairs=%d)  lean(isPrimeS=%s, pairs=%d)" % (n, a[0], a[1], b[0], b[1]))
        print("\n结论：REFUSE —— 两套实现不是同一套语义，本机结果作废")
        return 1

    print("\n逐点一致：%d/%d" % (len(points), len(points)))
    print("紧点：n=79 → %d 对；n=76 → %d 对" % (pairs_from(79), pairs_from(76)))
    print("\n结论：ACCEPT —— 一份完全不看 Lean 的实现在这批点上算出同一个数")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    finally:
        if os.path.exists(PROBE):
            os.remove(PROBE)
