#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
冻结自测.py —— 冻结链的负样本自测（跨平台，Windows / Linux 都能跑）。

一条"永远 exit 0"的门毫无价值。这里造七个案子，其中六个必须红。
全部在临时副本里做，不动正在用的包。

用法：python 冻结自测.py      → exit 0 = 14 项断言全过；1 = 有断言没过
"""

import importlib.util
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable

PASSED = 0
TOTAL = 0
FAILS = []


def chk(name, expect, got):
    global PASSED, TOTAL
    TOTAL += 1
    if str(expect) == str(got):
        PASSED += 1
        print("PASS  %-40s 期望 %s 实得 %s" % (name, expect, got))
        return True
    print("FAIL  %-40s 期望 %s 实得 %s" % (name, expect, got))
    FAILS.append(name)
    return False


def load_freeze():
    spec = importlib.util.spec_from_file_location("fz", os.path.join(HERE, "冻结.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run(wd):
    p = subprocess.run([PY, "冻结.py"], cwd=wd, capture_output=True)
    out = (p.stdout + p.stderr).decode("utf-8", "replace")
    return p.returncode, out


def upd(wd, reason):
    p = subprocess.run([PY, "冻结.py", "--update", reason], cwd=wd, capture_output=True)
    return p.returncode, (p.stdout + p.stderr).decode("utf-8", "replace")


def chain_len(wd):
    with io.open(os.path.join(wd, "冻结.json"), encoding="utf-8") as f:
        return len(json.load(f)["链"])


def main():
    fz = load_freeze()
    wd = tempfile.mkdtemp(prefix="冻结自测_")
    try:
        for rel in fz.FILES + ["冻结.json"]:
            s = os.path.join(HERE, rel)
            d = os.path.join(wd, rel)
            os.makedirs(os.path.dirname(d), exist_ok=True)
            shutil.copy2(s, d)
        print("搬入 %d 个文件到 %s\n" % (len(fz.FILES) + 1, wd))

        print("=== 案 0：干净状态必须绿 ===")
        rc, _ = run(wd)
        chk("干净状态", 0, rc)

        print("=== 案 1：改源码一个字节，必须红并指名 O14.lean ===")
        lean = os.path.join(wd, "O14.lean")
        raw = open(lean, "rb").read()
        open(lean, "wb").write(raw.replace(b"\n", b"\n ", 1))
        rc, out = run(wd)
        chk("改 O14.lean", 1, rc)
        chk("指名到 O14.lean", True, "O14.lean：已变、未进链" in out)
        open(lean, "wb").write(raw)

        print("=== 案 2：只改表不改链，必须红并指名表述 ===")
        tab = os.path.join(wd, "依赖图.tsv")
        traw = open(tab, "rb").read()
        open(tab, "ab").write("x\t1\tfake\n".encode("utf-8"))
        rc, out = run(wd)
        chk("改依赖图.tsv", 1, rc)
        chk("指名到依赖图.tsv", True, "依赖图.tsv：已变、未进链" in out)
        open(tab, "wb").write(traw)
        rc, _ = run(wd)
        chk("恢复后回绿", 0, rc)

        print("=== 案 3：改末节理由，必须红（账不能回填） ===")
        cj = os.path.join(wd, "冻结.json")
        cwear = open(cj, "rb").read()
        c = json.loads(cwear.decode("utf-8"))
        c["链"][-1]["理由"] = "偷偷改一下理由"
        io.open(cj, "w", encoding="utf-8", newline="\n").write(
            json.dumps(c, ensure_ascii=False, indent=1, sort_keys=True))
        rc, out = run(wd)
        chk("改末节理由", 1, rc)
        chk("报'被改过'", True, "被改过" in out)
        open(cj, "wb").write(cwear)

        print("=== 案 4：删中间节点，必须红（链条不能抽页） ===")
        for tag in ("一", "二"):
            with io.open(os.path.join(wd, "规模.py"), "a", encoding="utf-8", newline="\n") as f:
                f.write("\n# 自测用注释%s\n" % tag)
            upd(wd, "第 N 节：规模.py 追加一行注释，用来造中间节点测抽页")
        rc, _ = run(wd)
        chk("三节状态", 0, rc)
        three = open(cj, "rb").read()
        c = json.loads(three.decode("utf-8"))
        if len(c["链"]) >= 3:
            del c["链"][1]
            for i, nd in enumerate(c["链"], 1):
                nd["序号"] = i
            io.open(cj, "w", encoding="utf-8", newline="\n").write(
                json.dumps(c, ensure_ascii=False, indent=1, sort_keys=True))
            rc, _ = run(wd)
            chk("抽掉中间一节", 1, rc)
        else:
            chk("抽掉中间一节", 1, "只有 %d 节，造不出中间节" % len(c["链"]))
        open(cj, "wb").write(three)

        print("=== 案 5：空理由 / 敷衍理由追加，必须拒 ===")
        rc, _ = upd(wd, "短")
        chk("理由过短", 1, rc)
        rc, _ = upd(wd, "更新")
        chk("理由是'更新'", 1, rc)

        print("=== 案 6：无变化时追加，不许写空节点 ===")
        before = chain_len(wd)
        rc, _ = upd(wd, "第 N 节：这一节根本没有文件变化，应当被拒")
        after = chain_len(wd)
        chk("无变化不写节点（退出码）", 0, rc)
        chk("无变化不写节点（节数）", before, after)

        print("\n=== 锚点 ===")
        p = subprocess.run([PY, "冻结.py", "--锚"], cwd=wd, capture_output=True)
        print((p.stdout + p.stderr).decode("utf-8", "replace").strip())
    finally:
        shutil.rmtree(wd, ignore_errors=True)

    print("\n通过 %d / %d" % (PASSED, TOTAL))
    if FAILS:
        print("未过：" + "、".join(FAILS))
    return 0 if PASSED == TOTAL else 1


if __name__ == "__main__":
    sys.exit(main())
