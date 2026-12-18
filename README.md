
[![七道门验证](https://github.com/miditi/o14-subtractive-primality/actions/workflows/verify.yml/badge.svg)](https://github.com/miditi/o14-subtractive-primality/actions/workflows/verify.yml)

**English** · [中文正文见下](#中文正文)

# What this is

A primality kernel written in Lean 4 where **primality is defined by repeated subtraction only** — no `%`, no division, no sieve — with **zero axioms** and **zero `sorry`**, plus a machine-decidable acceptance story: anybody, on a clean machine, either gets `exit 0` with byte-identical fingerprints, or a non-zero exit that **names the file that changed**.

## The claim, in one line each

| # | Claim | How it is checked |
|---|---|---|
| 1 | This is the same source it says it is | 7 gates: statement text, proof bodies, axiom audit, glossary, attribution, leverage order, kernel-constant closure of all 245 theorems |
| 2 | The math text was not silently edited | a freeze chain: 6 signed sections over 26 files, one `FREEZE-ANCHOR` line you copy out of the repo |
| 3 | Lean is not the only thing agreeing with Lean | two independent implementations (Python and C++), same purely-subtractive arithmetic, compared point-by-point against `lake env lean` |
| 4 | One byte matters | change one byte → the chain goes red **before** compilation and prints the file plus old/new hash |

## Verify it in about 90 seconds

```bash
git clone https://github.com/miditi/o14-subtractive-primality && cd o14-subtractive-primality
curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y   # if you have no elan
export PATH=$HOME/.elan/bin:$PATH
python3 跑CI.py        # 14 steps, ~86 s on a 2-core box; exit 0 = pass
python3 冻结.py        # 0.1–0.2 s; prints the freeze anchor
```

Want to see the "one byte" claim for yourself, without trusting me:

```bash
# add a single space to any comment line in O14.lean, then
python3 冻结.py        # exit 1, names O14.lean, shows old/new sha256 prefix, line count unchanged
```

## Evidence from a third-party machine (GitHub-hosted runner, not mine)

| Run | What | Result | Time |
|---|---|---|---|
| [50295647515](https://github.com/miditi/o14-subtractive-primality/actions/runs/50295647515) | `main @ 46b0bed`, all steps | **success** (15/15) | 74 s |
| [50296112618](https://github.com/miditi/o14-subtractive-primality/actions/runs/50296112618) | `main @ e9538a2` | **success** | 73 s |
| [50295972170](https://github.com/miditi/o14-subtractive-primality/actions/runs/50295972170) | probe: **one space** appended to a comment in `O14.lean` | **failure** at the freeze-chain step in 5 s, naming `O14.lean` (`b636d1c4c1b5…` → `75bf2cdd1509…`, lines 3263→3263) | 5 s |

## Read this before you use a single theorem

In the O8 subtractive domain, **`n < 3` is not prime** — 0, 1 and 2 are all rejected. This differs from number theory, where 2 is prime. The bridge to the standard notion (`isPrimeStd_iff_isPrimeSub`) holds **only for n ≥ 3**. Quote that sentence whenever you quote a result from this repo.

## What it is not

- Not a proof of Goldbach. `pairs_ge_one_at_97` and friends are finite facts; the lower-bound theorem stated here is strictly stronger than binary Goldbach and remains open.
- Not fast. `decide` on the kernel is ~40–50× slower than `#eval`; self-imposed cap around 40 bits. It is a semantics artefact, not a primality service.
- Not Mathlib-scale. 3263 lines, 245 theorems, 50 definitions, zero imports.

## What it is good for

1. **A template** for "machine-decidable acceptance": seven gates + freeze chain + an independent implementation, portable to any repo that must prove it is itself.
2. **An oracle**: if you write a fast primality routine in any language, cross-check it against this one on n ≤ 200 and see where the two disagree (the `--inject` / `--注入错误` switches demonstrate a planted disagreement).
3. **A reference semantics**: what primality looks like when allowed nothing but subtraction.

Repo language note: source comments, gate scripts and the Chinese section below are in Chinese; the code and the gates are the deliverable, the prose is commentary.

---

## 中文正文

# O14 · 减法判素内核（Subtractive Primality Kernel）

一个**零公理、纯减法**的判素 / 偶数表出计数内核，用 Lean 4 写成，配七道自动门 + 冻结链 + 两套独立实现对撞。
它的目标不是"证明哥德巴赫"，而是**让一台没人参与机器对"这份东西是不是它自己声称的那份"给出 exit code**。

```
lean --version      # 4.37.1
lake build          # exit 0
python3 跑CI.py     # 14 步全 PASS（Linux，约 86 s）
```

## 先声明定义域（不声明就等于骗人）

O8 减法定义域里 **n < 3 一律不算素数**：0、1、2 全部拒。这与标准数论"2 是素数"不同。
与标准定义的桥 `isPrimeStd_iff_isPrimeSub` 只在 **n ≥ 3** 上成立。凡是引用本包结论，先引用这句话。

## 三层套接（全部只用减法，没有 `%`、没有除法、没有筛）

| 层 | 定义 | 做法 |
|---|---|---|
| `subCntS m n` | n 里能减掉几个 m | 反复减，计数 |
| `dvdS m n` | m 整除 n | `subCntS m n * m = n`（商乘回） |
| `primeLoop n m fuel` | 试除循环 | `m*m > n` 停；`dvdS m n` 判非素；否则 `m+2` |
| `isPrimeS n` | 判素 | `n<3` → false；`dvdS 2 n` → false；否则 `primeLoop n 3 n` |
| `pairsFrom n p f` | 偶数的对表示计数 | 数 `p ∈ [2,n]` 且 `p` 与 `2n−p` 都判素 |

## 七道门：每道只否一件事

| 门 | 否什么 | 判据 |
|---|---|---|
| 1 陈述钉死 | 改签名 / 改陈述文本 | 全量签名文本逐字符 |
| 2 证明体钉死 | 改证明体 | 全量证明体哈希 |
| 3 公理审计 | 偷偷加公理、`sorry` | 白名单双向核对，`sorryAx` 必须为 0 |
| 4 词表核对 | 术语换词 | 词表四列对齐 |
| 5 公理归因 | 账上说不清来源 | 每条带账声明必须指名 |
| 6 杠杆 | 清账顺序被改 | 与归因表交叉对账 |
| 7 依赖图钉死 | 换内核常量 | 全量定理的常量闭包逐条比 |

外加三个第〇步：**配置自检**（yml 引用脚本存在、`GITHUB_PATH` 写法、道门编号连续）、**规模留痕**（行数/定理/定义由脚本算，人不许手填）、**冻结链**（见下）。

## 冻结链：改了没记账就红

```
python3 冻结.py               # 校验：磁盘必须等于末节快照，链不能断
python3 冻结.py --update "理由"  # 追加一节（理由 ≥8 字，不许写"更新"）
python3 冻结.py --锚           # 打印那行要抄到仓库外的东西
python3 冻结.py --历史         # 列账
```

每节存 25 个文件的全量 sha256 快照，节哈希由内容算出并用"父"指针串联 → 删节 / 改旧理由 / 换顺序都会断链并指名第几节。
**它防不了"从第一节重写整条链"**——那只能靠仓库外那行锚点：

```
FREEZE-ANCHOR 5 990dd24cc9b0509634df9c0f8cd12b7a52f8d661d616b60a68e2e52f95199749 2026-12-18 19:58:49
```

负样本自测（`python3 冻结自测.py`，14 项断言）覆盖：干净必绿 / 改源码一字节必红并指名 / 只改表必红 / 改末节理由必红 / 抽中间一节必红 / 理由过短或写"更新"必拒 / 无变化不写空节点。

## 两套独立实现对撞：不再只有 Lean 自己说自己对

七道门 + 冻结链保证的是"源码是那一份、公理是那一集、闭包是那个闭包"——**全部是 Lean 自证**。
所以另有**两份完全不看 Lean 的实现**在同一批点上各算一遍：

```
python3 对撞判素.py --max 200      # 语言 1（Python）：198/198 逐点一致，约 1.7 s
cc -O2 -std=c++17 -o 对撞判素_cpp 对撞判素.cpp && ./对撞判素_cpp --max 200   # 语言 2（C++）：201/201
python3 对撞判素.py --注入错误      # 负样本：域边界写错一格 → exit 1 并指名分歧点
./对撞判素_cpp --inject            # 同上，C++ 版
```

- 两套实现都只看定义，不看一行 Lean；它们生成 ASCII 名探针（`_xcheck.lean` / `_xcpp.lean`），让内核 `#eval` 跑出真值，再逐点比。
- 紧点：`n=79 → 5 对`、`n=76 → 4 对`（下界命题的左右两侧）。
- **C++ 不更快**：这一步 99% 的时间在 Lean 子进程（本机 1.6 s / 云主机 13.7 s），C++ 自算不到 1 ms。C++ 的价值是**换运行时**——整数宽度、溢出、边界写法全不同，两套同值才排除"某种语言的默认语义在帮忙"。

## 它做不到什么（写在前面，免得第二次被打脸）

- **不证 Goldbach**。`下界 5` 等价于"所有 ≥154 的偶数至少 5 对表示"，严格强于二元 Goldbach，是开问题。包里给的是两侧夹 + 有界全称 + 见证式下界，不假装做出。
- **不发现新素数**。自定点上限约 40 点，`decide` 比 `#eval` 慢 40–50 倍，100 点以上必超时。
- **不追平 mathlib**。这是判据模板与可复算证据包，不是数学贡献。

## 这个包能帮什么（只有三种）

1. **判据模板**：下一层项目起手直接复用"七门 + 冻结链 + 对撞"，不必重造门。
2. **可复算证据包**：零公理、跨平台逐字节同一、改一字节必红并指名。方法可搬到任何要追责的地方。
3. **语义参照 / oracle**：别人写快速判素，可拿这包交叉验证，含反例搜索（`--注入错误` / `--inject` 就是演示）。

判据只有两条：陌生人跑出 exit 0；或者有人拿它当 oracle 抓到别人的 bug。

## 目录

```
O14.lean                     内核（3263 行 / 245 定理 / 50 定义 / 零 import / sorryAx 0）
陈述.tsv 证明体.tsv 依赖图.tsv 公理白名单.tsv   四张语义表（--update 生成，只许追加）
公理归因.tsv 杠杆.tsv 词表.tsv                  三张账表
陈述钉死.py 证明体钉死.py 审计.py 词表核对.py     七道门
公理归因.py 杠杆.py 依赖图钉死.py
规模.py 冻结.py 冻结自测.py 校验CI配置.py 跑CI.py
对撞判素.py 对撞判素.cpp                        两套独立实现（Python / C++）
.github/workflows/verify.yml                    CI：14 步，装 elan → 自检 → 冻结链 → 构建 → 对撞 → 七门
```

## 外部复算证据（GitHub 托管 runner，第三方机器）

| 运行 | 内容 | 结果 | 耗时 |
|---|---|---|---|
| run 50295647515 | main @ 46b0bed，15 步全跑 | **success**，14 步 + Set up/Complete job 全绿 | 74 s（12:30:40→12:31:54 UTC） |
| run 50295972170 | 探针分支：`O14.lean` 第 185 行注释末尾加**一个空格**（一个字节，行数不变） | **failure**，第〇步冻结链即红，指名 `O14.lean`：末节点 `b636d1c4c1b5…` → 现在 `75bf2cdd1509…`，行 3263→3263，exit 1 | 5 s |

第一条：干净机器上跑出 exit 0（不是我这台）。
第二条：改一字节必 exit≠0 并指名——而且是在构建之前就红，不等 Lean 编译。

自己复算：

```
git clone https://github.com/miditi/o14-subtractive-primality
cd o14-subtractive-primality
export PATH=$HOME/.elan/bin:$PATH          # 没装过：curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y
python3 跑CI.py                             # 14 步，约 86 s（2 核云主机实测 85.7–86.5 s）
python3 冻结.py                             # 单跑冻结链：0.1–0.2 s，print FREEZE-ANCHOR
```

## 许可

MIT，见 `LICENSE`。
