# 配置体检：你递的那份 yml 有两处硬错，机器抓住了

结论先行：你贴的那份 yml，**照抄上去第一次推送必挂**。`校验CI配置.py` 对着它跑，exit 1，指名两处：

1. **`echo "HOME/.elan/bin" >> GITHUB_PATH` —— 两个 `$` 都掉了**。真实效果：往当前目录一个名叫 `GITHUB_PATH` 的文件里写了一行字面量 `HOME/.elan/bin`，PATH 一点没变，下一行 `lake build` 直接 `lake: command not found`。
2. **道门编号串了**：你把 `lake build` 编成"第一道门"，于是"第八道门 - 依赖图钉死"——**七道门被数成八道**，且每道门的号都错位一位。你自己的正文里也写着"八步（lake build + 七道 Python 脚本）""依次跑六个 Python 脚本"——脚本数是 **7**，不是 6。

## 一、体检器：五条规则（都不需要推送就能判）

| 规则 | 查什么 |
|---|---|
| R1 | YAML 能解析 |
| R2 | 每条 `run` 里 `python3 X.py` 的 X 存在 |
| R3 | `GITHUB_PATH` 必须带 `$`；写进去的路径必须含 `$HOME` 展开 |
| R4 | "第 N 道门"的编号与名字，必须与规范清单（七道门，构建不算门）逐条对齐 |
| R5 | 装 elan 必须排在 `lake build` 之前 |

## 二、对撞：你的提案 vs 库里的 yml

你的提案（`外部/她的提案.yml`）：

```
R1 通过
R2 通过
R3 失败：GITHUB_PATH 写法有问题（这条错了，后面 lake 一定找不到）：
  [安装 elan] 缺 $GITHUB_PATH：echo "HOME/.elan/bin" >> GITHUB_PATH
  [安装 elan] 路径缺 $HOME 展开：echo "HOME/.elan/bin" >> GITHUB_PATH
R4 失败：道门编号/顺序不对（拿到 8 条，规范 7 条）
  第一道门 → lake build      规范应为：陈述钉死
  第二道门 → 陈述钉死        规范应为：证明体钉死
  …（全部错位一位）
  第八道门 → 依赖图钉死      规范应为：（多余）
结论：2 条规则不过，配置不可用   exit=1
```

库里的 `verify.yml`：

```
R1 通过 / R2 通过 / R3 通过 / R4 通过（7 条）/ R5 通过
结论：配置可用   exit=0
```

## 三、顺手核了两件你也提过的事（都是机器结论，不是转述）

- **elan 官方 URL**：`https://elan.lean-lang.org/elan-init.sh` → **HTTP 200**（10 191 字节），脚本内第 30 行写明 `-y  Disable confirmation prompt.`。所以 `curl … | sh -s -- -y` 这个装法成立。现在库里那条 `raw.githubusercontent.com/leanprover/elan/master/elan-init.sh` 也是 200。两条都能用，你那条是官方文档口径，我保留原来的并注明两条皆可。
- **"总耗时约 3 分钟"**：这是估计，本机证不了 runner 上的冷构建。按纪律记"未测"，不填数。

## 四、这一轮真做进去的两件东西

1. **`校验CI配置.py`**，并且把它接成 yml 的**新第〇步**（在 `lake build` 之前）。以后谁改 yml 改坏了，CI 在装工具链后第一步就红，不用等构建跑完。
2. **`.github/pull_request_template.md`**：七道门逐条勾选 + "四张表任何一张变了必须说清为什么（白名单是收紧还是放宽）" + "本地先跑 `跑CI.py`，别拿 CI 当调试器"。

改完按 yml 再跑一遍（`跑CI.py`）：**11 步、8 跑 3 跳，全 PASS，89.3 秒**。

## 五、缺口表

| 缺口 | 现状 |
|---|---|
| runner 上真实执行 | `n/a`，`gh` 未登录、无远端 |
| 冷构建耗时 | 未测（热构建不能当数） |
| 干净 checkout 支撑度 | 未测 |
| `pyyaml` 在 runner 上是否预装 | 未测；yml 里已写 `python3 -c "import yaml" 2>/dev/null \|\| pip install -q pyyaml` 兜底，**该兜底未在 runner 上验证** |
| claim.json | 1/235，其余 `n/a` |
| 主文件 | 未动：3152 行 / 235 定理 / 50 定义 / sorryAx 0 |

## 六、账

- 你那份 yml：**两处硬错**——`$HOME`/`$GITHUB_PATH` 两个 `$` 全掉（PATH 不生效，`lake` 找不到）；道门编号把 build 算成第一道门、七道门数成八道；
- 你正文里"六个 Python 脚本"是错的，实际 **7 个**；
- `校验CI配置.py` 五条规则，对你提案 exit 1、对库里 yml exit 0；
- elan 官方 URL 实测 200、`-y` 脚本内确证；
- 新第〇步"配置自检"已接进 yml；PR 检查清单已落盘；
- 按 yml 复跑：11 步 8 跑 3 跳全 PASS，89.3 秒；
- 仓库：`2d8f824`，54 个文件，未推送（无凭据）。
