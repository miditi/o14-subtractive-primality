#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
冻结.py —— 冻结链：把"这一格机器补不了，必须由人看 diff"换成"机器看链"。

为什么要它
----------
七道门管的是"源码是不是那一份"。管不了的是"表是不是偷偷跟着源码一起改"：
只改源码不改表 → 门红；表与源码一起改 → 门绿。这一格原先写在 PR 模板里，
标着"机器补不了，必须由人看 diff"。人不看，这格就是敞开的。

冻结链把这格补上：
  1. 每次改动（源码、表、门脚本、yml）都必须追加一个链条节点，节点带"为什么"；
  2. 节点记录全量快照的 sha256，节点自己的哈希由内容算出；
  3. 每个节点用"父"指向上一节点的哈希 —— 想删旧账、想改旧理由、想调换顺序，
     都会把后面的链一起打断，校验当场 exit 1 并指名断在哪一节；
  4. 磁盘现状必须等于末节点快照，否则"文件已变、未进链"。
所以"一起改就绿"变成了"一起改就必须记账，账不能回填"。

它能做到什么、做不到什么（说在前头，不许当它万能）
------------------------------------------------
  做到：留痕、防回填、防悄悄改、防删节。
  做不到：防"从第一节就重写整条链"——那需要仓库外的锚点。
         锚点最便宜的形式：`python3 冻结.py --锚` 打出一行哈希，抄到手机/纸上/提交说明里。
         仓库一改，那行哈希就与仓库对不上，谁都能看出来。

用法
----
  python3 冻结.py                      # 校验：链完整 + 磁盘与末节点一致 → exit 0/1
  python3 冻结.py --update "理由"       # 追加节点（理由不得少于 8 个字，且不许写"更新"两字了事）
  python3 冻结.py --锚                  # 打印外部锚点一行
  python3 冻结.py --历史                # 列全部节点：序号/时间/理由/节点哈希前 12 位

退出码：0 = 链完整且与磁盘一致；1 = 链断 / 被改 / 未进链 / 参数错
"""

import hashlib
import io
import json
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CHAIN = os.path.join(HERE, "冻结.json")

# 冻结面：语义 + 口径 + 门本身。改门脚本也算改口径，必须记账。
FILES = [
    "O14.lean",
    "lean-toolchain",
    "lakefile.toml",
    "陈述.tsv",
    "证明体.tsv",
    "依赖图.tsv",
    "公理白名单.tsv",
    "公理归因.tsv",
    "杠杆.tsv",
    "词表.tsv",
    "陈述钉死.py",
    "证明体钉死.py",
    "依赖图钉死.py",
    "审计.py",
    "词表核对.py",
    "公理归因.py",
    "杠杆.py",
    "校验CI配置.py",
    "规模.py",
    "冻结.py",
    ".github/workflows/verify.yml",
    ".github/pull_request_template.md",
    "跑CI.py",
    "冻结自测.py",
    "对撞判素.py",
    "对撞判素.cpp",
]

VERSION = 1
MIN_REASON = 8
LAZY = ("更新", "改", "修改", "fix", "update", "同步")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def count_lines(path):
    n = 0
    with open(path, "rb") as f:
        for _ in f:
            n += 1
    return n


def count_theorems(path):
    if not path.endswith(".lean"):
        return None
    n = 0
    with io.open(path, encoding="utf-8", errors="replace") as f:
        for ln in f:
            if re.match(r"^theorem\s", ln):
                n += 1
    return n


def snapshot():
    snap = {}
    for rel in FILES:
        p = os.path.join(HERE, rel)
        if not os.path.exists(p):
            snap[rel] = {"sha256": None, "缺失": True}
            continue
        item = {"sha256": sha256(p), "行": count_lines(p), "字节": os.path.getsize(p)}
        t = count_theorems(p)
        if t is not None:
            item["定理"] = t
        snap[rel] = item
    return snap


def canon(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def node_hash(node):
    body = {k: v for k, v in node.items() if k != "节点哈希"}
    return hashlib.sha256(canon(body).encode("utf-8")).hexdigest()


def load():
    if not os.path.exists(CHAIN):
        return None
    with io.open(CHAIN, encoding="utf-8") as f:
        return json.load(f)


def save(chain):
    with io.open(CHAIN, "w", encoding="utf-8", newline="\n") as f:
        f.write(json.dumps(chain, ensure_ascii=False, indent=1, sort_keys=True))
        f.write("\n")


def verify(chain):
    """返回 (码, 消息列表)。只报第一条致命，其余全部列出。"""
    msgs = []
    if chain is None:
        return 1, ["冻结链不存在：先跑 python3 冻结.py --update \"理由\""]
    if chain.get("版本") != VERSION:
        return 1, ["冻结链版本不符：文件 %r，脚本 %r" % (chain.get("版本"), VERSION)]
    nodes = chain.get("链") or []
    if not nodes:
        return 1, ["冻结链是空的"]

    prev = None
    for i, nd in enumerate(nodes, 1):
        if nd.get("序号") != i:
            return 1, ["第 %d 节序号错（写的是 %r）——链条被插过或删过" % (i, nd.get("序号"))]
        if nd.get("父") != prev:
            return 1, ["第 %d 节父指针断：应为 %s，写的是 %s" % (
                i, (prev or "null")[:12], (str(nd.get("父")) or "null")[:12])]
        calc = node_hash(nd)
        if calc != nd.get("节点哈希"):
            return 1, ["第 %d 节被改过：内容算出 %s，文件里写 %s" % (
                i, calc[:12], str(nd.get("节点哈希"))[:12])]
        reason = (nd.get("理由") or "").strip()
        if len(reason) < MIN_REASON:
            return 1, ["第 %d 节理由太短（%d 字）：链条节必须写清为什么改" % (i, len(reason))]
        prev = calc

    last = nodes[-1]
    cur = snapshot()
    diffs = []
    for rel in FILES:
        a = last["文件"].get(rel, {})
        b = cur.get(rel, {})
        if b.get("缺失"):
            diffs.append("%s：末节点有、磁盘上没有（被删了）" % rel)
            continue
        if a.get("sha256") != b.get("sha256"):
            diffs.append("%s：已变、未进链（末节点 %s… → 现在 %s…，行 %s→%s）" % (
                rel,
                str(a.get("sha256"))[:12], b["sha256"][:12],
                a.get("行", "?"), b.get("行", "?")))
    if diffs:
        return 1, ["磁盘与末节不一致："] + ["  " + d for d in diffs] + [
            "  → 改了就记账：python3 冻结.py --update \"为什么改\""]

    # 规模单调：定理数不许悄悄减少
    prev_thm = None
    for i, nd in enumerate(nodes, 1):
        t = nd["文件"].get("O14.lean", {}).get("定理")
        if t is None:
            continue
        if prev_thm is not None and t < prev_thm:
            return 1, ["第 %d 节定理数从 %d 掉到 %d：删定理必须在新节点理由里写明" % (i, prev_thm, t)]
        prev_thm = t

    msgs.append("冻结链完整：%d 节，末节 %s" % (len(nodes), prev[:12]))
    msgs.append("磁盘与末节一致：%d 个文件逐字节对上（O14.lean %s 行 / %s 定理）" % (
        len(FILES),
        last["文件"].get("O14.lean", {}).get("行", "?"),
        last["文件"].get("O14.lean", {}).get("定理", "?")))
    return 0, msgs


def do_update(reason):
    reason = (reason or "").strip()
    if len(reason) < MIN_REASON:
        print("拒绝：理由至少 %d 个字，说清为什么改（会写进链，删不掉）" % MIN_REASON)
        return 1
    if reason in LAZY:
        print("拒绝：%r 不算理由" % reason)
        return 1

    chain = load()
    if chain is None:
        chain = {"版本": VERSION, "链": []}
    else:
        code, msgs = verify(chain)
        # 允许"文件改了还没记账"再补记；但链本身断了就不许追加
        if msg := [m for m in msgs if "父指针" in m or "被改过" in m or "序号错" in m]:
            print("拒绝追加：既有链已经不完整")
            for m in msg:
                print("  " + m)
            return 1

    snap = snapshot()
    missing = [k for k, v in snap.items() if v.get("缺失")]
    if missing:
        print("拒绝：冻结面里有文件不存在：%s" % ", ".join(missing))
        return 1

    if chain["链"]:
        last = chain["链"][-1]
        if all(last["文件"].get(rel, {}).get("sha256") == snap[rel]["sha256"] for rel in FILES):
            print("没有变化：与末节完全相同，不写空节点")
            return 0

    nd = {
        "序号": len(chain["链"]) + 1,
        "时间": time.strftime("%Y-%m-%d %H:%M:%S"),
        "理由": reason,
        "父": chain["链"][-1]["节点哈希"] if chain["链"] else None,
        "文件": snap,
    }
    nd["节点哈希"] = node_hash(nd)
    chain["链"].append(nd)
    save(chain)
    print("已追加第 %d 节：%s" % (nd["序号"], nd["节点哈希"][:12]))
    print("理由：%s" % reason)
    return 0


def do_anchor():
    chain = load()
    if not chain or not chain.get("链"):
        print("冻结链不存在或为空")
        return 1
    last = chain["链"][-1]
    print("FREEZE-ANCHOR %d %s %s" % (last["序号"], last["节点哈希"], last["时间"]))
    print("把这一行抄到仓库外（手机备忘 / 提交说明 / 纸上）。仓库被从第一节重写时，这行哈希会对不上。")
    return 0


def do_history():
    chain = load()
    if not chain:
        print("冻结链不存在")
        return 1
    for nd in chain["链"]:
        print("%3d  %s  %s  %s" % (nd["序号"], nd["时间"], nd["节点哈希"][:12], nd["理由"]))
    return 0


def main(argv):
    if len(argv) >= 2 and argv[1] == "--update":
        return do_update(" ".join(argv[2:]))
    if len(argv) >= 2 and argv[1] == "--锚":
        return do_anchor()
    if len(argv) >= 2 and argv[1] == "--历史":
        return do_history()
    if len(argv) >= 2:
        print("用法：冻结.py [--update \"理由\" | --锚 | --历史]")
        return 1

    code, msgs = verify(load())
    for m in msgs:
        print(m)
    if code == 0:
        print("\n冻结通过：账没被回填，盘上就是账上那一份。")
    else:
        print("\n冻结失败：链条对不上，先看清是哪一节/哪个文件。")
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv))
