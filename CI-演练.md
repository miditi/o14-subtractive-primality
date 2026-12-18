# CI 演练：verify.yml 能不能直接用（真按 yml 跑了一遍）

结论先行：**yml 不用再"写一遍"，它已经在库里。这一轮做的是核它能不能直接用**——`跑CI.py` 从 yml 里把 `run` 命令抽出来，按 CI 的顺序在本机逐条执行：10 步里 8 步真跑、2 步跳过，**全 PASS，91.7 秒**。负控（故意把 `陈述.tsv` 一位改掉）→ 第 4 步 **FAIL exit 1**，证明这套跑法不是橡皮章。仓库也已就位，`push` 只差凭据。

## 一、YAML 本身

`pyyaml 6.0.2` 解析通过：`name: 七道门验证`，`on: [push, pull_request]`，`jobs.gates.steps` 10 条。没有缩进错、没有 `:` 漏引号、中文名字段不是关键字。

## 二、按 yml 逐条跑（真执行，不是看）

`跑CI.py` 做的事：读 yml → 取每条 `steps[].run` → `bash -e -c` 在本机跑 → 报 exit code、耗时、最后一句输出。

| 步 | 门 | exit | 耗时 | 最后一句话 |
|---|---|---|---|---|
| 1 | `actions/checkout@v4` | SKIP | — | 本机无需 checkout |
| 2 | Install elan | SKIP | — | 本机 elan 已装 |
| 3 | 构建 `lake build` | PASS | 1.5s | Build completed successfully (5 jobs). |
| 4 | 陈述钉死 | PASS | 0.3s | 235 条签名文本，一个字符都没动 |
| 5 | 证明体钉死 | PASS | 0.1s | 235 条证明体文本，一个字符都没动 |
| 6 | 公理审计（P2/P7 + 白名单双向 + sorryAx） | PASS | 12.6s | 审计通过 |
| 7 | 词表核对 | PASS | 4.0s | 四列都能被机器对上 |
| 8 | 公理归因 | PASS | 4.9s | 表：公理归因.tsv |
| 9 | 杠杆图（含归因交叉对账） | PASS | 4.7s | 表：杠杆.tsv |
| 10 | 依赖图钉死 | PASS | 63.6s | 235 条定理的内核常量闭包，一个常量都没换 |

总 91.7 秒。

## 三、负控：这套跑法会不会"永远绿"

在副本里把 `陈述.tsv` 中 `pairs_ge_one_at_97` 的指纹改成 `000000000000`，再跑一遍：

```
[3] 第〇步 · 构建 → exit 0  1.5s
[4] 第一道门 · 陈述钉死 → exit 1  0.3s
     pairs_ge_one_at_97  表里 000000000000  现在 cd9ec176e934
结论：1 步失败      exit=1
```

它停在第一个失败处、指名到行、退出码非零。**"全绿"不是因为不会红。**

## 四、补测：把"干净 checkout + 冷构建"真做了一遍

`git clone . .clone-test`（54 个被追踪文件、无 `.lake/`），在克隆里跑：

- **冷构建实测 83 秒**（`lake build`，2 核，无缓存，5 jobs，exit 0）——原来估的 80 秒算撞上了，但现在这是**实测数**，不是估数。
- **干净 checkout 跑整套 11 步：全 PASS，92.2 秒**（配置自检 0.3s / 构建 0.3s 已热 / 陈述 0.3s / 证明体 0.1s / 审计 7.1s / 词表 3.7s / 归因 4.4s / 杠杆 4.5s / 依赖图 71.4s）。

所以"51（现 54）个被追踪文件够不够支撑七道门"这个问题，**已测，答案是够**。

## 五、还剩下的诚实边界

1. **runner 环境**：`ubuntu-latest` + 首次 `curl` 装 elan 的真实行为（网络、权限、`GITHUB_PATH` 生效顺序）——`n/a`，`gh` 未登录、无远端，没在 runner 上跑过。
2. **runner 上 pyyaml 是否预装**：`n/a`；yml 里写了 `python3 -c "import yaml" 2>/dev/null || pip install -q pyyaml` 兜底，**兜底本身未在 runner 验证**。

所以：yml 的"命令与顺序"已被机器验过；yml 的"在 runner 上首次跑"仍属未测。

## 五、顺带把仓库备好了

`git init -b main` + 首个提交 `52205ed`，入库 **51 个文件**（`.lake/`、`外部/`、探针 `_p*.lean`、`__pycache__` 全部用 `.gitignore` 挡在外面）。

`gh auth status` → **未登录**，无远端，`git push` 不可行。这一步只差凭据：拿到认证后 `git remote add origin …` + `git push -u origin main`，Actions 就会按 `verify.yml` 自己跑一遍——那才是第四节点名的那三个 `n/a` 的闭合法。

## 六、缺口表

| 缺口 | 现状 |
|---|---|
| runner 上真实执行 | `n/a`，无凭据、无远端 |
| 冷构建耗时 | **已测：83 秒**（2 核，无缓存） |
| 干净 checkout 能否支撑七道门 | **已测通过**：54 文件、11 步全 PASS、92.2 秒 |
| claim.json | 1/235，其余 `n/a` |
| 主文件 | 未动：3152 行 / 235 定理 / 50 定义 / sorryAx 0 |

## 七、账

- yml 不需要再写一遍：它已在 `.github/workflows/verify.yml`，pyyaml 解析通过，10 步；
- 按 yml 真跑：8 步 PASS、2 步 SKIP（checkout / 装 elan），总 91.7 秒，exit 0；
- 负控：改 `陈述.tsv` 一位 → 第 4 步 FAIL exit 1，指名 `表里 000000000000 / 现在 cd9ec176e934`；
- 补测：干净 clone 里冷构建 **83 秒**、整套 11 步 **92.2 秒全 PASS** —— 原两个 `n/a` 闭合；
- 仍剩 `n/a`：runner 上真实执行、runner 上 pyyaml 预装；
- 本地仓库已就位：`main` @ `52205ed`，51 个文件；`gh` 未登录，push 只差凭据；
- 主文件未动：3152 行 / 235 定理 / 50 定义 / sorryAx 0。
