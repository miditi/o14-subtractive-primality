#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""校验 CI 配置：给 verify.yml 做静态体检，错的配置在推送前就拒。

为什么要有这一层：yml 写错时，GitHub 那边的报错往往出现在"跑起来之后"，
而最常见的三种错都能在本地一眼查出来：
  R1 YAML 能解析；
  R2 每条 `run` 引用的 .py 必须存在；
  R3 `GITHUB_PATH` 必须带 `$`（写成 GITHUB_PATH 会写进一个同名文件，PATH 根本不变），
     且写进去的路径必须含 `$HOME` 展开（写死 "HOME/..." 是字面量）；
  R4 "第 N 道门" 的编号与名字必须与规范清单一一对应：七道门 + 构建（构建不算门）；
  R5 安装 elan 的步必须排在 `lake build` 之前。

用法：
  python3 校验CI配置.py                     # 校验默认的 .github/workflows/verify.yml
  python3 校验CI配置.py 别的.yml             # 校验指定文件（例如别人递来的提案）
"""
import io
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT = os.path.join(HERE, ".github", "workflows", "verify.yml")

CANON = ["陈述钉死", "证明体钉死", "审计", "词表核对", "公理归因", "杠杆", "依赖图钉死"]


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT
    if not os.path.exists(path):
        print(f"R1 失败：找不到 {path}")
        return 1
    try:
        import yaml
        doc = yaml.safe_load(io.open(path, encoding="utf-8"))
    except Exception as e:
        print(f"R1 失败：YAML 解析不了 —— {e}")
        return 1
    print(f"R1 通过：YAML 解析成功（{os.path.basename(path)}）")

    job = next(iter(doc["jobs"].values()))
    steps = job["steps"]
    bad = 0

    # R2：run 里引用的 .py 必须存在
    miss = []
    for s in steps:
        for m in re.finditer(r"python3\s+([^\s;&|]+\.py)", s.get("run") or ""):
            if not os.path.exists(os.path.join(HERE, m.group(1))):
                miss.append(m.group(1))
    if miss:
        print(f"R2 失败：引用了不存在的脚本 {sorted(set(miss))}")
        bad += 1
    else:
        print("R2 通过：run 里引用的 .py 全部存在")

    # R3：GITHUB_PATH 的写法
    bad3 = []
    for s in steps:
        run = s.get("run") or ""
        for ln in run.splitlines():
            if "GITHUB_PATH" in ln:
                if "$GITHUB_PATH" not in ln:
                    bad3.append((s.get("name"), "缺 $GITHUB_PATH", ln.strip()))
                if "$HOME" not in ln:
                    bad3.append((s.get("name"), "路径缺 $HOME 展开", ln.strip()))
    if bad3:
        print("R3 失败：GITHUB_PATH 写法有问题（这条错了，后面 lake 一定找不到）：")
        for n, why, ln in bad3[:5]:
            print(f"  [{n}] {why}：{ln}")
        bad += 1
    else:
        print("R3 通过：GITHUB_PATH 写法正确")

    # R4：道门编号与规范清单逐条对应
    got = []
    for s in steps:
        n = s.get("name") or ""
        m = re.search(r"第([一二三四五六七八九十]+)道门", n)
        if m:
            got.append((m.group(1), n))
    names = [n for _, n in got]
    ok4 = len(got) == len(CANON) and all(CANON[i][:2] in names[i] for i in range(len(CANON)))
    if ok4:
        print(f"R4 通过：七道门编号连续、顺序与规范一致（{len(got)} 条）")
    else:
        print(f"R4 失败：道门编号/顺序不对（拿到 {len(got)} 条，规范 {len(CANON)} 条）")
        for i, (num, n) in enumerate(got):
            want = CANON[i] if i < len(CANON) else "（多余）"
            print(f"  第{num}道门 → {n}　规范应为：{want}")
        bad += 1

    # R5：装 elan 在 build 之前
    idx_elan = idx_build = None
    for i, s in enumerate(steps):
        run = s.get("run") or ""
        if "elan-init.sh" in run:
            idx_elan = i
        if re.search(r"(?m)^\s*lake build\s*$", run):
            idx_build = i
    if idx_elan is None or idx_build is None:
        print("R5 跳过：没找到 elan 安装步或 lake build 步")
    elif idx_elan > idx_build:
        print("R5 失败：装 elan 排在 lake build 之后，build 必挂")
        bad += 1
    else:
        print("R5 通过：装 elan 在 lake build 之前")

    print("\n结论：" + ("配置可用" if bad == 0 else f"{bad} 条规则不过，配置不可用"))
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
