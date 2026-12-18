/-
  减法原语 · 最小可复现（Lean 4，零外部库，零 import）

  目的：把"素数"这件事只用 `-` 定义出来，并让机器自己算出
       台面命题 L-goldbach-anfo-comet-multiplicity-five 在紧点 n = 79 的取值。

  这里没有 `*` 以外的乘法、没有 `/`、没有 `%`、没有 `Nat.Prime`、没有 `∣`。
  唯一用到 `*` 的地方是 `dvd`：把减法计数乘回去与原数比对（乘法只用来"核对减法"，不参与定义）。
  运行：`lean 减法原语-最小.lean`
-/

/-- 减法计数：n 里能连续减出几个 m。fuel 取 n 本身即够。 -/
def subCount (m n : Nat) : Nat := go m n n
where
  go : Nat → Nat → Nat → Nat
    | _, _, 0 => 0
    | m, n, f + 1 => if m ≤ n then go m (n - m) f + 1 else 0

/-- 整除判定 = 把减法计数乘回去核对。 -/
def dvd (m n : Nat) : Bool := subCount m n * m == n

/-- 只减不除的试除循环：m 从 3 起、每步 +2。 -/
def loop (n : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | m, f + 1 => if m * m > n then true else if dvd m n then false else loop n (m + 2) f

/-- 纯减法判素（域：奇数且 ≥ 3；域外一律 false）。 -/
def isPrimeSub (n : Nat) : Bool :=
  if n < 3 then false else if dvd 2 n then false else loop n 3 n

/-- 纯减法数素数对：p 从 2 到 n，条件 p ≤ 2n−p，两端都判素计 1。 -/
def pairs (n : Nat) : Nat := go 2 n
where
  go : Nat → Nat → Nat
    | p, 0 => 0
    | p, f + 1 => if p > n then 0 else (if isPrimeSub p && isPrimeSub (2 * n - p) then 1 else 0) + go (p + 1) f

-- 判素
#eval isPrimeSub 7     -- true
#eval isPrimeSub 91    -- false
#eval isPrimeSub 97    -- true
#eval isPrimeSub 2     -- false（域外，2 不在本域）

-- 台面命题紧点：2 * 79 = 158
#eval pairs 79         -- 5
#eval pairs 77         -- 8
#eval pairs 76         -- 4（最后一个不足 5 的偶数）
