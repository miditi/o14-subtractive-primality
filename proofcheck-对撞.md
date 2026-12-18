# 与 proofcheck 对撞：7 条规则逐条对，两处补进我们自己的门

结论先行：**proofcheck 是真货，本地跑通了，对我们的工件判 VERIFIED（exit 0）。**上一轮"`npm install -g proofcheck`"是错的——官方 README 与文章都写明"npm package is not published yet"，registry 实测 `https://registry.npmjs.org/proofcheck` = **404**。只能源码装。

而且它替我们抓到了自家门禁的一个真洞：**声明了但从未使用的 `axiom`，我们旧版 `审计.py` 判 exit 0（放过），它判 P7 FAIL / NEEDS-REVIEW / exit 1。**

## 一、7 条规则原文（来源：作者文章 + 仓库 README）

| 规则 | 级别 | 查什么 |
|---|---|---|
| P1 NO-SORRY | HIGH | 任何 `.lean` 里不许有 `sorry`/`admit`/`sorryAx`（除 `.lake/`、`lakefile.lean`） |
| P2 NO-NATIVE-DECIDE | MEDIUM | 不许 `native_decide`/`Lean.trustCompiler`/`@[implemented_by]`，除非 claim 披露 |
| P3 AXIOM-INVENTORY | HIGH | 不许非标准公理证据；标准集 = `propext`、`Classical.choice`、`Quot.sound` |
| P4 STATEMENT-MATCHES-CLAIM | HIGH | 文件里的定理陈述与 claim.json 空白归一后逐字相符 |
| P5 TOOLCHAIN-PINNED | MEDIUM | `lean-toolchain` 存在且与 claim 的版本一致；Mathlib 修订须出现在 lakefile |
| P6 CHECKER-VERSION-KNOWN-BUGS | MEDIUM（只警告） | 报出该 Lean 版本已报告的可疑完备性 bug 数量（Bernstein 快照 20261125） |
| P7 NO-CUSTOM-AXIOM-DECL | MEDIUM | 不许自造 `axiom` 声明，除非在 claim/config 白名单 |

判定：任一 HIGH 挂 → `NOT-CHECKED`；只有 MEDIUM 挂或规则被跳过 → `NEEDS-REVIEW`；全过 → `VERIFIED`。P6 永不影响判定。

## 二、真跑：装、造工件、三案对撞

装（源码，非 npm）：

```
git clone --depth 1 https://github.com/techdevfun/proofcheck.git
npm install && npm run build          # tsc 通过，dist/cli.js 生成
```

工件 `外部/工件/`：`O14.lean`（3152 行）+ `lean-toolchain`（v4.37.1）+ `claim.json`（定理 `pairs_ge_one_at_97`，陈述逐字抄文件）。

| 工件 | 造的错 | proofcheck 判定 | exit |
|---|---|---|---|
| 工件（干净） | 无 | `VERIFIED`，P1–P7 全 PASS，P6 WARN | 0 |
| 工件-sorry | 加 `theorem zz : (1:Nat)=2 := by sorry` | `NOT-CHECKED`，P1 FAIL + P3 FAIL | 1 |
| 工件-axiom | 加 `axiom dead_fake : False`（**从未使用**） | `NEEDS-REVIEW`，**P7 FAIL**（P1/P3 都 PASS） | 1 |

干净案的原文（截要）：

```
P1 NO-SORRY PASS [HIGH] no sorry/admit/sorryAx in 1 Lean file(s)
P3 AXIOM-INVENTORY PASS [HIGH] static inventory: no non-standard axiom evidence
P4 STATEMENT-MATCHES-CLAIM PASS [HIGH] - O14.lean:3138: theorem pairs_ge_one_at_97 : 1 ≤ pairsFrom 97 2 97
P5 TOOLCHAIN-PINNED PASS [MEDIUM] lean-toolchain pins leanprover/lean4:v4.37.1
Verdict: VERIFIED
```

CI 一行版：`node dist/cli.js check 工件` → `VERIFIED 工件`，exit 0。

## 三、逐条对照：它的规则 vs 我们的门

| 它 | 我们 | 谁强 |
|---|---|---|
| P1 NO-SORRY（文本） | `审计.py` 查 `sorryAx` 计数（内核公理表） | **我们强**：内核级，连带依赖里的 sorry 也算；它只扫本仓库文本 |
| P2 NO-NATIVE-DECIDE | **原来没有** → 本轮补进 `审计.py`（去注释后扫三记号） | 补齐 |
| P3 AXIOM-INVENTORY（静态、声明级） | 193 条逐条 `#print axioms` + 白名单双向比对 | **我们强**：它自认"只能证明出现了非标准公理，不能证明公理集恰好是三条" |
| P4 STATEMENT-MATCHES-CLAIM | 无 claim.json；只有 `词表.tsv`（词→对象→定理→公理集） | 它强在"陈述逐字"，我们强在"公理集逐条" |
| P5 TOOLCHAIN-PINNED | `lean-toolchain` 存在（v4.37.1），但无 claim 对照 | 大体相当，缺 claim 对照 |
| P6 KNOWN-BUGS | 无 | n/a：我们没接 Bernstein 快照 |
| P7 NO-CUSTOM-AXIOM-DECL | **原来没有** → 本轮补进 `审计.py` | 补齐；这是它替我们抓到的真洞 |

## 四、P7 那个洞的实测（补前 / 补后）

工件里加 `axiom dead_fake : False` 且**不引用**：

- 旧 `审计.py`（补丁前）：**exit 0，审计通过**——因为旧逻辑只看"哪条声明带公理"，声明了不用就没人带账；
- `proofcheck`：P7 FAIL → `NEEDS-REVIEW` → exit 1；
- 新 `审计.py`（补丁后）：`违规（P7 NO-CUSTOM-AXIOM-DECL）：源码里有自造 axiom 声明：O14.lean:3152: axiom dead_fake : False` → exit 1。

补法（`审计.py` 新增 `static_rules()`，放在 `measure()` **之前**，纯文本、不靠 olean）：

1. `strip_comments()`：去 `--` 行尾与 `/- -/` 块注释，只留代码；
2. P7：代码里出现 `^\s*(unsafe\s+)?axiom\s` 即违规；
3. P2：代码里出现 `native_decide` / `Lean.trustCompiler` / `implemented_by` 即违规。

实测（真库）：`P2 命中 0（native_decide/trustCompiler/implemented_by）；P7 自造 axiom 声明 0`，四道门全 exit 0——O14.lean 里本来就没有 `axiom` 声明、没有 `native_decide`、没有 `@[implemented_by]`，这三条是"规则补齐"，不是"修 bug"。

顺带验了注释剥离：在文件里写一行 `-- 注释里写 native_decide 不该被抓` 并另加一条真用 `native_decide` 的定理 → `P2 命中 1`（不是 2），只报真代码那行。

## 五、这一轮的四案（G/H/I/J，接上轮 A–F）

| 案 | 造的错 | 门 | 补前 | 补后 | 证据 |
|---|---|---|---|---|---|
| G | 两条声明公理集互换（`five_mul_add`↔`N_Z_disjoint`） | `审计.py` | 已抓 | 已抓 | `违规：白名单登记得比实测宽` exit 1 |
| H | 篡改 `公理归因.tsv` 一行（`N_not_subset_Z` tool→core） | `杠杆.py` | **漏**（无断言） | exit 1 | `漂移：N_not_subset_Z 表里 core / 重算 tool` |
| I | 声明 `axiom dead_fake : False` 但不用 | `审计.py` | **漏** exit 0 | exit 1 | `P7：O14.lean:3152: axiom dead_fake : False` |
| J | 定理里真用 `native_decide` | `审计.py` | **漏**（无规则） | exit 1 | `P2 命中 1 → native_decide ← theorem nd_x ...` |

H 的补法：`杠杆.py` 现在把自算归因与 `公理归因.tsv` 逐行比对，任一漂移或带账声明缺行 → exit 1。真库 193 条全对齐，exit 0。

## 六、缺口表

| 缺口 | 现状 |
|---|---|
| claim.json 覆盖全部 235 条定理 | 只给 1 条（`pairs_ge_one_at_97`）写了，其余 `n/a` |
| P6 KNOWN-BUGS 快照 | 未接，`n/a` |
| `--recheck`（proofcheck 调真工具链） | 我们不需要：自家门禁本来就是内核级；其 README 自认"live path 只做过 stub 测试" |
| proofcheck 装法 | 源码装（npm 包未发布，registry 404 实测）；本轮已装好在 `外部/proofcheck` |
| 主文件 | 未动：3152 行 / 235 定理 / 50 定义 / sorryAx 0 / 四道门全 exit 0 |

## 七、账

- proofcheck 7 条规则：文章 + 仓库拿到原文，逐条列出，**不再是 n/a**；
- 真跑：干净工件 `VERIFIED` exit 0；sorry 工件 `NOT-CHECKED` exit 1；自造 axiom 工件 `NEEDS-REVIEW` exit 1；
- 它抓出我们一个真洞：**声明未使用的 `axiom` 旧门禁放过**（exit 0），已补 P7；
- 同时补 P2（native_decide/trustCompiler/implemented_by）；注释剥离实测有效（命中 1 不是 2）；
- `杠杆.py` 补交叉断言：归因表与自算漂移 → exit 1（H 案实测）；
- G 案（公理集互换）实测 exit 1；
- `npm install -g proofcheck` 是错的，包未发布（404），只能源码装——上一轮那句话撤回；
- 主库四道门复跑：全 exit 0。
