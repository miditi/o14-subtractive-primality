#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""跑CI：把 verify.yml 里写的命令，在本机按顺序逐条执行，报每步 exit code。

它证明的是：yml 里写的命令可执行、顺序对、文件名对得上、每一步真能 exit 0。
它不证明：GitHub runner（ubuntu + elan 首次安装 + checkout）无坑——那要有远程仓库。

用法：
  python3 跑CI.py            # 全跑（跳过 uses: 与环境准备步）
  python3 跑CI.py --stop-soft  # 某步失败也继续，最后统一汇总
"""
import io
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
YML = os.path.join(HERE, ".github", "workflows", "verify.yml")
ENV = dict(os.environ)
ENV["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + ENV.get("PATH", "")
SKIP = ("actions/checkout@v4",)


def load_steps():
    import yaml
    d = yaml.safe_load(io.open(YML, encoding="utf-8"))
    job = next(iter(d["jobs"].values()))
    return job["steps"]


def main():
    soft = "--stop-soft" in sys.argv
    steps = load_steps()
    rows = []
    t_all = time.time()
    for i, s in enumerate(steps, 1):
        name = s.get("name") or s.get("uses") or f"step{i}"
        if s.get("uses") in SKIP:
            print(f"[{i}] 跳过（uses: {s['uses']}，本机无需 checkout）")
            rows.append((i, name, "SKIP", 0.0, ""))
            continue
        if "elan" in (name.lower()) or "elan-init" in (s.get("run") or ""):
            print(f"[{i}] 跳过（环境准备：本机 elan 已装；CI 上这步负责装 elan）")
            rows.append((i, name, "SKIP", 0.0, "本机已具备"))
            continue
        cmd = s.get("run")
        if not cmd:
            print(f"[{i}] 跳过（无 run）")
            rows.append((i, name, "SKIP", 0.0, ""))
            continue
        t0 = time.time()
        r = subprocess.run(["bash", "-e", "-c", cmd], cwd=HERE, env=ENV,
                           capture_output=True, text=True)
        dt = time.time() - t0
        tail = (r.stdout or "").strip().splitlines()
        tail = tail[-1] if tail else ""
        print(f"[{i}] {name} → exit {r.returncode}  {dt:.1f}s")
        if r.returncode != 0:
            err = (r.stderr or "").strip().splitlines()
            if err:
                print("     stderr: " + err[-1][:200])
            if tail:
                print("     stdout: " + tail[:200])
            rows.append((i, name, f"FAIL {r.returncode}", dt, tail[:80]))
            if not soft:
                return report(rows, t_all, 1)
            continue
        rows.append((i, name, "PASS", dt, tail[:80]))
    return report(rows, t_all, 0)


def report(rows, t_all, code):
    print("\n步\t门\texit\t耗时\t最后一句话")
    for i, name, st, dt, tail in rows:
        print(f"{i}\t{name[:34]}\t{st}\t{dt:.1f}s\t{tail}")
    print(f"\n总耗时 {time.time() - t_all:.1f}s")
    bad = [r for r in rows if r[2].startswith("FAIL")]
    print("结论：" + ("全部通过（跳过项见上）" if not bad else f"{len(bad)} 步失败"))
    return code


if __name__ == "__main__":
    sys.exit(main())
