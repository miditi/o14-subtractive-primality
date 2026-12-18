/-!
  O14.lean —— 减法判素的机器验证（Lean 4 内核，零外部库）

  全程只用一条指令：`-`（Nat.sub）。没有除法、没有乘方、没有 Mathlib。

  T0  减法计数的界：减 k 次之后剩下的余数 < 除数（"必然停在 r < m"）
  T1  算法 ⇔ 乘法判据：`k 份相同的 m` 与 `n = k * m` 双向等价
  T2  判据 ⇔ 有真因子：`3 ≤ n`、`n ≠ 4` 时等价于"存在真因子"
  T3  逐例：9/15/21/25/121 是合数；3/11 不是
-/

namespace O14

/-- 减法计数：r 反复减 m，返回减了多少次。只有一个算子 `-`。 -/
def subCnt (m : Nat) : Nat → Nat
  | r => if h : 0 < m ∧ m ≤ r then 1 + subCnt m (r - m) else 0
termination_by r => r
decreasing_by
  /- 公理根：这里原本走默认 `decreasing_tactic`，它带出 propext / Classical.choice / Quot.sound。
     换成一发核心引理 `Nat.sub_lt`（r - m < r），根即零公理。见《公理-解释表》第四节。 -/
  exact Nat.sub_lt (Nat.lt_of_lt_of_le h.1 h.2) h.1

/-- 减完剩下的余数。余数为 0 ⇔ 链能收口（闭环）。 -/
def rem (m r : Nat) : Nat := r - subCnt m r * m

/-- 合数（减法版）：n 能被某个 m ≥ 2 减到【恰好归零】，且份数 ≥ 3。 -/
def IsCompositeSub (n : Nat) : Prop :=
  ∃ m : Nat, 2 ≤ m ∧ 3 ≤ subCnt m n ∧ rem m n = 0

/-- 标准素性（自行定义，不引用外部库）：n ≥ 2 且无非平凡因子。 -/
def IsPrimeStd (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-! ### T0 -/

theorem subCnt_step {m r : Nat} (h1 : 0 < m) (h2 : m ≤ r) :
    subCnt m r = 1 + subCnt m (r - m) := by
  rw [subCnt]
  simp only [h1, h2, and_self, dite_eq_left]

theorem subCnt_zero_of_lt {m r : Nat} (h : r < m) : subCnt m r = 0 := by
  rw [subCnt]
  simp only [show ¬(0 < m ∧ m ≤ r) by omega, dite_eq_right, not_false_iff]

theorem subCnt_mul_le {m : Nat} (hm : 0 < m) : ∀ r, subCnt m r * m ≤ r := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    by_cases hr : m ≤ r
    · have hs := subCnt_step hm hr
      have ih' := ih (r - m) (by omega)
      rw [hs, Nat.add_mul, Nat.one_mul]
      omega
    · have hs := subCnt_zero_of_lt (by omega : r < m)
      rw [hs]
      omega

theorem rem_lt {m : Nat} (hm : 0 < m) : ∀ r, rem m r < m := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    by_cases hr : m ≤ r
    · have hs := subCnt_step hm hr
      have ih2 : r - m - subCnt m (r - m) * m < m := by
        simpa [rem] using ih (r - m) (by omega)
      unfold rem
      rw [hs, Nat.add_mul, Nat.one_mul, ← Nat.sub_sub]
      exact ih2
    · have hs := subCnt_zero_of_lt (by omega : r < m)
      unfold rem
      rw [hs]
      omega

theorem subCnt_spec {m r : Nat} (hm : 0 < m) :
    r = subCnt m r * m + rem m r ∧ rem m r < m := by
  have h1 := subCnt_mul_le hm r
  unfold rem
  exact ⟨(Nat.add_sub_of_le h1).symm, rem_lt hm r⟩

/-! ### T1 -/

/-- 若 r 恰好是 k 份 m，减法正好减 k 次。 -/
theorem subCnt_mul {m : Nat} (hm : 0 < m) : ∀ k, subCnt m (k * m) = k := by
  intro k
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact subCnt_zero_of_lt (by omega)
  | succ k ih =>
    have hpos : m ≤ (k + 1) * m := by rw [Nat.succ_mul]; omega
    rw [subCnt_step hm hpos]
    have hsub : (k + 1) * m - m = k * m := by rw [Nat.succ_mul]; omega
    rw [hsub, ih]
    omega

theorem compositeSub_imp_mul {n : Nat} (h : IsCompositeSub n) :
    ∃ k m : Nat, 3 ≤ k ∧ 2 ≤ m ∧ n = k * m := by
  obtain ⟨m, hm2, hk, hrem⟩ := h
  refine ⟨subCnt m n, m, hk, hm2, ?_⟩
  have := subCnt_spec (m := m) (r := n) (by omega)
  unfold rem at hrem
  omega

theorem mul_imp_compositeSub {n k m : Nat} (hk : 3 ≤ k) (hm : 2 ≤ m) (h : n = k * m) :
    IsCompositeSub n := by
  refine ⟨m, hm, ?_, ?_⟩
  · rw [h, subCnt_mul (by omega)]
    exact hk
  · unfold rem
    rw [h, subCnt_mul (by omega)]
    omega

/-- **T1（主定理）**：减法算法 ⇔ "k 份相同的 m"，双向等价。 -/
theorem compositeSub_iff_mul (n : Nat) :
    IsCompositeSub n ↔ ∃ k m : Nat, 3 ≤ k ∧ 2 ≤ m ∧ n = k * m := by
  constructor
  · exact compositeSub_imp_mul
  · rintro ⟨k, m, hk, hm, h⟩
    exact mul_imp_compositeSub hk hm h

/-! ### T2 -/

theorem compositeSub_imp_dvd {n : Nat} (h : IsCompositeSub n) :
    ∃ d : Nat, 1 < d ∧ d < n ∧ d ∣ n := by
  obtain ⟨k, m, hk, hm, hn⟩ := (compositeSub_iff_mul n).mp h
  have h3m : m < 3 * m := by omega
  have hle : 3 * m ≤ k * m := Nat.mul_le_mul_right m hk
  refine ⟨m, by omega, ?_, ⟨k, by rw [hn, Nat.mul_comm]⟩⟩
  omega

theorem dvd_imp_compositeSub {n d : Nat} (h1 : 1 < d) (h2 : d < n) (h3 : d ∣ n) (h4 : n ≠ 4) :
    IsCompositeSub n := by
  obtain ⟨c, hc⟩ := h3
  rcases c with _ | _ | _ | c
  · rw [Nat.mul_zero] at hc; omega
  · rw [Nat.mul_one] at hc; omega
  · have hd3 : 3 ≤ d := by
      rcases Nat.lt_or_ge d 3 with h | h
      · have hd2 : d = 2 := by omega
        exact absurd (by rw [hc, hd2] : n = 4) h4
      · exact h
    exact mul_imp_compositeSub (k := d) (m := 2) hd3 (by omega) hc
  · exact mul_imp_compositeSub (k := c + 3) (m := d) (by omega) (by omega)
      (by rw [hc, Nat.mul_comm])

/-- **T2（主定理）**：`n ≥ 3`、`n ≠ 4` 时，"k ≥ 3 份相同的 m" ⇔ "存在真因子"。
    n = 4 是唯一例外：4 = 2 + 2 只有两份，被 k ≥ 3 挡在门外。
    奇数域里没有 4，所以这条在域内不需要例外。 -/
theorem compositeSub_iff_dvd {n : Nat} (hn : 3 ≤ n) (h4 : n ≠ 4) :
    IsCompositeSub n ↔ ∃ d : Nat, 1 < d ∧ d < n ∧ d ∣ n := by
  constructor
  · exact compositeSub_imp_dvd
  · rintro ⟨d, h1, h2, h3⟩
    exact dvd_imp_compositeSub h1 h2 h3 h4

/-! ### T3：逐例 -/

example : IsCompositeSub 9 := mul_imp_compositeSub (k := 3) (m := 3) (by decide) (by decide) rfl
example : IsCompositeSub 15 := mul_imp_compositeSub (k := 5) (m := 3) (by decide) (by decide) rfl
example : IsCompositeSub 21 := mul_imp_compositeSub (k := 7) (m := 3) (by decide) (by decide) rfl
example : IsCompositeSub 25 := mul_imp_compositeSub (k := 5) (m := 5) (by decide) (by decide) rfl
example : IsCompositeSub 121 := mul_imp_compositeSub (k := 11) (m := 11) (by decide) (by decide) rfl

/-- 3 不是合数：唯一写法 1+1+1 的基 m = 1，被 `2 ≤ m` 挡住。 -/
example : ¬ IsCompositeSub 3 := by
  intro h
  obtain ⟨k, m, hk, hm, hn⟩ := (compositeSub_iff_mul 3).mp h
  have hge : 3 * 2 ≤ k * m := Nat.mul_le_mul hk hm
  omega

/-- 11 不是合数：11 只有 1 和 11 两个因子，写成 k ≥ 3 份必然对不上。 -/
example : ¬ IsCompositeSub 11 := by
  intro h
  obtain ⟨k, m, hk, hm, hn⟩ := (compositeSub_iff_mul 11).mp h
  have hm3 : m ≤ 3 := by
    rcases Nat.lt_or_ge 3 m with hlt | hge
    · have : 3 * 4 ≤ k * m := Nat.mul_le_mul hk (by omega : 4 ≤ m)
      omega
    · exact hge
  have hm23 : m = 2 ∨ m = 3 := by omega
  rcases hm23 with h2 | h3
  · subst h2; omega
  · subst h3; omega

-- 内核自证：没有 sorry，没有额外公理
#print axioms O14.compositeSub_iff_mul
#print axioms O14.compositeSub_iff_dvd
/-! ## 补丁区：审计清单里的盲区，逐条搬进类型 -/

/-! ### 盲区 8：乘法-free 的余数算子 -/

/-- 余数算子，全程只有减法：r 反复减 m，减不动了剩下的就是它。定义体里没有 `*` `/` `%`。 -/
def modBySub (m : Nat) : Nat → Nat
  | r => if h : 0 < m ∧ m ≤ r then modBySub m (r - m) else r
termination_by r => r
decreasing_by
  /- 同一刀：`r - m < r`。 -/
  exact Nat.sub_lt (Nat.lt_of_lt_of_le h.1 h.2) h.1

theorem modBySub_step {m r : Nat} (h1 : 0 < m) (h2 : m ≤ r) :
    modBySub m r = modBySub m (r - m) := by
  rw [modBySub]
  simp only [h1, h2, and_self, dite_eq_left]

theorem modBySub_stop {m r : Nat} (h : ¬(0 < m ∧ m ≤ r)) : modBySub m r = r := by
  rw [modBySub]
  exact dif_neg h

theorem modBySub_eq_rem {m : Nat} (hm : 0 < m) : ∀ r, modBySub m r = rem m r := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    by_cases hr : m ≤ r
    · have hs : modBySub m r = modBySub m (r - m) := modBySub_step hm hr
      have ih' := ih (r - m) (by omega)
      have hc := subCnt_step hm hr
      rw [hs, ih']
      unfold rem
      rw [hc, Nat.add_mul, Nat.one_mul, ← Nat.sub_sub]
    · have hlt : r < m := by omega
      have hs : modBySub m r = r := modBySub_stop (by omega)
      have hc : subCnt m r = 0 := subCnt_zero_of_lt hlt
      rw [hs]
      unfold rem
      rw [hc]
      omega

/-- 任何 m 的整数倍，反复减 m 必然归零。 -/
theorem modBySub_mul_self {m k : Nat} (hm : 0 < m) : modBySub m (k * m) = 0 := by
  rw [modBySub_eq_rem hm]
  unfold rem
  rw [subCnt_mul hm]
  omega

/-- **盲区 8 结案**：判据可以完全不用乘法写出来。
    `*` 只出现在定理里，是元语言的桥；算子本身只有减法。 -/
theorem compositeSub_mulFree (n : Nat) :
    IsCompositeSub n ↔ ∃ m : Nat, 2 ≤ m ∧ 3 ≤ subCnt m n ∧ modBySub m n = 0 := by
  constructor
  · rintro ⟨m, hm, hk, hr⟩
    exact ⟨m, hm, hk, by rw [modBySub_eq_rem (by omega)]; exact hr⟩
  · rintro ⟨m, hm, hk, hr⟩
    exact ⟨m, hm, hk, by rw [← modBySub_eq_rem (by omega)]; exact hr⟩

/-! ### 盲区 1：筛法翻转（拿基数删，不是拿候选找） -/

/-- 基数 d 把 n 删掉：n 被 d 减到恰好归零，且份数 ≥ 3。 -/
def RemovedBy (d n : Nat) : Prop := 2 ≤ d ∧ modBySub d n = 0 ∧ 3 ≤ subCnt d n

/-- 筛完之后活着：没有任何基数能删掉它。 -/
def Survives (n : Nat) : Prop := ¬ ∃ d : Nat, RemovedBy d n

/-- **盲区 1 结案**：筛子的效果 = 判据的效果。翻转是视角，不是另一套逻辑。 -/
theorem survives_iff (n : Nat) : Survives n ↔ ¬ IsCompositeSub n := by
  constructor
  · intro h hc
    obtain ⟨m, hm, hk, hr⟩ := (compositeSub_mulFree n).mp hc
    exact h ⟨m, hm, hr, hk⟩
  · rintro h ⟨d, hd, hr, hk⟩
    exact h ((compositeSub_mulFree n).mpr ⟨d, hd, hk, hr⟩)

/-! ### 盲区 7：平方停条件不用乘法 -/

/-- **盲区 7 结案**：`d*d ≤ N` 可以用纯减法判定成 `d ≤ subCnt d N`。
    所以"筛到 d² > N 为止"这句在减法域里合法，不必偷偷用乘法。 -/
theorem sq_stop_iff {d N : Nat} (hd : 0 < d) : d * d ≤ N ↔ d ≤ subCnt d N := by
  obtain ⟨hN, hr⟩ := subCnt_spec (m := d) (r := N) hd
  constructor
  · intro hsq
    rcases Nat.lt_or_ge (subCnt d N) d with hlt | hge
    · have h1 : subCnt d N + 1 ≤ d := by omega
      have h2 : (subCnt d N + 1) * d ≤ d * d := Nat.mul_le_mul_right d h1
      rw [Nat.succ_mul] at h2
      omega
    · exact hge
  · intro hle
    have h2 : d * d ≤ subCnt d N * d := Nat.mul_le_mul_right d hle
    omega

/-! ### 盲区 2 / 3：两层分开，两两互异只给槽位层 -/

/-- 两两互异。**只用于哥德巴赫槽位层**，不用于素性判定。 -/
def PairwiseNe (P Q R : Nat) : Prop := P ≠ Q ∧ Q ≠ R ∧ P ≠ R

/-- 哥德巴赫三槽：三项两两互异；或退化成两项（R = 0，空槽）。 -/
def Goldbach3 (E : Nat) : Prop :=
  (∃ P Q R : Nat, 1 ≤ P ∧ 1 ≤ Q ∧ 1 ≤ R ∧ PairwiseNe P Q R ∧ E = P + Q + R)
  ∨ (∃ P Q : Nat, 1 ≤ P ∧ 1 ≤ Q ∧ P ≠ Q ∧ E = P + Q + 0)

theorem three_not_composite : ¬ IsCompositeSub 3 := by
  intro h
  obtain ⟨k, m, hk, hm, hn⟩ := (compositeSub_iff_mul 3).mp h
  have hge : 3 * 2 ≤ k * m := Nat.mul_le_mul hk hm
  omega

theorem eleven_not_composite : ¬ IsCompositeSub 11 := by
  intro h
  obtain ⟨k, m, hk, hm, hn⟩ := (compositeSub_iff_mul 11).mp h
  have hm3 : m ≤ 3 := by
    rcases Nat.lt_or_ge 3 m with hlt | hge
    · have : 3 * 4 ≤ k * m := Nat.mul_le_mul hk (by omega : 4 ≤ m)
      omega
    · exact hge
  have hm23 : m = 2 ∨ m = 3 := by omega
  rcases hm23 with h2 | h3
  · subst h2; omega
  · subst h3; omega

theorem thirteen_not_composite : ¬ IsCompositeSub 13 := by
  intro h
  obtain ⟨k, m, hk, hm, hn⟩ := (compositeSub_iff_mul 13).mp h
  have hm4 : m ≤ 4 := by
    rcases Nat.lt_or_ge 4 m with hlt | hge
    · have : 3 * 5 ≤ k * m := Nat.mul_le_mul hk (by omega : 5 ≤ m)
      omega
    · exact hge
  have hm234 : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm234 with h2 | h3 | h4
  · subst h2; omega
  · subst h3; omega
  · subst h4; omega

/-- **盲区 2 / 3 结案**：同一条三槽式子 3+3+7 = 13，
    槽位层不合格（有两个 3），但 13 不被判合数。
    "加法槽里的同值重复" 冒充 "减法筛选里的同因子重复" —— 当着内核的面被否掉。 -/
theorem layer_separation :
    (3 + 3 + 7 = 13) ∧ ¬ PairwiseNe 3 3 7 ∧ ¬ IsCompositeSub 13 := by
  refine ⟨by decide, ?_, thirteen_not_composite⟩
  unfold PairwiseNe
  decide

/-- 13 在槽位层仍可保留：1 + 5 + 7 三项互异。 -/
theorem thirteen_has_good_rep : Goldbach3 13 := by
  left
  exact ⟨1, 5, 7, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide⟩, by decide⟩

/-! ### 盲区 4：2 / 1 / 0 的口径 -/

/-- 域：奇数且 ≥ 3。偶数（含 2）在域外，是靠域排除，不是靠判据排除。 -/
def InDomain (n : Nat) : Prop := 3 ≤ n ∧ n % 2 = 1

theorem two_not_in_domain : ¬ InDomain 2 := by unfold InDomain; omega

theorem two_not_composite : ¬ IsCompositeSub 2 := by
  intro h
  obtain ⟨k, m, hk, hm, hn⟩ := (compositeSub_iff_mul 2).mp h
  have hge : 3 * 2 ≤ k * m := Nat.mul_le_mul hk hm
  omega

theorem one_not_composite : ¬ IsCompositeSub 1 := by
  intro h
  obtain ⟨k, m, hk, hm, hn⟩ := (compositeSub_iff_mul 1).mp h
  have hge : 3 * 2 ≤ k * m := Nat.mul_le_mul hk hm
  omega

/-- 3 = 1+1+1 只有一份写法，而基 m = 1 被 `2 ≤ m` 挡住：1 只能当项，不能当基。 -/
theorem three_ones_blocked : (3 = 1 + 1 + 1) ∧ ¬ IsCompositeSub 3 :=
  ⟨by decide, three_not_composite⟩

/-! ### 盲区 5：k 不只 3 -/

/-- 只看"三份相同"这一层：n = 3 * m。 -/
def IsComposite3 (n : Nat) : Prop := ∃ m : Nat, 2 ≤ m ∧ n = 3 * m

theorem three_imp_composite {n : Nat} (h : IsComposite3 n) : IsCompositeSub n := by
  obtain ⟨m, hm, hn⟩ := h
  exact mul_imp_compositeSub (k := 3) (m := m) (by decide) hm hn

example : IsComposite3 9 := ⟨3, by decide, rfl⟩
example : IsComposite3 15 := ⟨5, by decide, rfl⟩
example : IsComposite3 21 := ⟨7, by decide, rfl⟩

/-- **盲区 5 结案**：25 在三份那一层抓不到。25 = 5 份 5，k = 5 —— 三份模板对它无效。 -/
theorem twentyFive_needs_five : IsCompositeSub 25 ∧ ¬ IsComposite3 25 := by
  refine ⟨mul_imp_compositeSub (k := 5) (m := 5) (by decide) (by decide) rfl, ?_⟩
  rintro ⟨m, hm, hn⟩
  omega

theorem twentyFive_k_is_five : subCnt 5 25 = 5 := subCnt_mul (by omega) 5

/-! ### 盲区 6：个位 5 -/

theorem five_mul_add (q : Nat) : (2 * q + 1) * 5 = 10 * q + 5 := by
  rw [Nat.add_mul, Nat.one_mul]
  have h : 2 * q * 5 = 10 * q := by
    rw [Nat.mul_assoc, Nat.mul_comm q 5, ← Nat.mul_assoc]
  rw [h]

theorem modBySub_ends5 {n q : Nat} (h : n = 10 * q + 5) : modBySub 5 n = 0 := by
  have hkey : n = (2 * q + 1) * 5 := by rw [five_mul_add]; omega
  rw [hkey]
  exact modBySub_mul_self (by decide : 0 < 5)

/-- **盲区 6 结案**：个位是 5 且大于 5 的数，反复减 5 必然归零，
    且份数 k = 2*(n/10)+1 ≥ 3。这是 d = 5 那一轮筛子的十进制显形，不是特例。 -/
theorem ends5_composite {n : Nat} (hgt : 5 < n) (h5 : n % 10 = 5) :
    IsCompositeSub n := by
  have h0 : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
  have h : n = 10 * (n / 10) + 5 := by omega
  have hq1 : 1 ≤ n / 10 := by
    rcases Nat.eq_zero_or_pos (n / 10) with hz | hp
    · rw [hz] at h; omega
    · omega
  exact mul_imp_compositeSub (k := 2 * (n / 10) + 1) (m := 5)
    (by omega) (by decide) (by rw [five_mul_add]; omega)

/-! ### 盲区 9：未进类型的部分，标 n/a，不写 sorry 冒充 -/

-- n/a 清单（不进类型、不作断言）：
-- n/a-1  哥德巴赫有限验证（10 万以内逐奇数找两两互异三素表示）
--        未做：需要先写可计算的筛表，WF 递归在核心里不化简，decide 走不通
-- n/a-2  筛到 d² > N 的实际轮数与每轮斩杀量
--        未做：同上，需要可计算求值，不是逻辑问题
-- n/a-3  "1 在筛选层保留还是排除"的取舍
--        已给事实（three_ones_blocked），取舍本身是约定，不是定理

#print axioms O14.compositeSub_iff_mul
#print axioms O14.compositeSub_iff_dvd
#print axioms O14.compositeSub_mulFree
#print axioms O14.survives_iff
#print axioms O14.sq_stop_iff
#print axioms O14.layer_separation
#print axioms O14.twentyFive_needs_five
#print axioms O14.ends5_composite
/-! ## 补丁区 II：目标钉死 —— 纯减法试除判素，不要乘法算 √n -/

theorem subCnt_zero_of_not_pos {m r : Nat} (h : ¬ 0 < m) : subCnt m r = 0 := by
  rw [subCnt]
  simp only [show ¬(0 < m ∧ m ≤ r) by omega, dite_eq_right, not_false_iff]

theorem mod_two_cases (a : Nat) : a % 2 = 0 ∨ a % 2 = 1 := by
  have h := Nat.mod_lt a (by decide : 0 < 2)
  omega

theorem odd_add_two {d : Nat} (h : d % 2 = 1) : (d + 2) % 2 = 1 := by
  have h2 := Nat.add_mod d 2 2
  rw [h] at h2
  rw [h2]

theorem odd_of_mul {a b : Nat} (h : (a * b) % 2 = 1) : a % 2 = 1 := by
  have hm : a * b % 2 = a % 2 * (b % 2) % 2 := Nat.mul_mod a b 2
  rw [h] at hm
  rcases mod_two_cases a with h0 | h1
  · rw [h0] at hm; simp at hm
  · exact h1

theorem odd_of_mul_right {a b : Nat} (h : (a * b) % 2 = 1) : b % 2 = 1 := by
  rw [Nat.mul_comm] at h
  exact odd_of_mul h

/-- 纯减法试除：n 里能减出几个 d、剩多少。返回 (份数, 余数)。
    递推只有 `n - d`，计数只有 `+1`（Nat.succ）。 -/
def subDivMod (n d : Nat) : Nat × Nat :=
  if h : 0 < d ∧ d ≤ n then
    let p := subDivMod (n - d) d
    (p.1 + 1, p.2)
  else (0, n)
termination_by n
decreasing_by
  /- 同一刀：默认/`omega` 换核心引理，`n - d < n`。 -/
  exact Nat.sub_lt (Nat.lt_of_lt_of_le h.1 h.2) h.1

/-- 试除给出的 (份数, 余数) 就是减法计数与减法余数：两条定义是同一次减。 -/
theorem subDivMod_eq (n d : Nat) : subDivMod n d = (subCnt d n, rem d n) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : 0 < d ∧ d ≤ n
    · have hs : subDivMod n d = (let p := subDivMod (n - d) d; (p.1 + 1, p.2)) := by
        rw [subDivMod, dif_pos h]
      rw [hs, ih (n - d) (by omega)]
      have hc := subCnt_step h.1 h.2
      apply Prod.ext
      · show subCnt d (n - d) + 1 = subCnt d n
        omega
      · show rem d (n - d) = rem d n
        unfold rem
        rw [hc, Nat.add_mul, Nat.one_mul]
        omega
    · have hs : subDivMod n d = (0, n) := by rw [subDivMod, dif_neg h]
      rw [hs]
      apply Prod.ext
      · show 0 = subCnt d n
        symm
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd; exact subCnt_zero_of_not_pos (by omega)
        · exact subCnt_zero_of_lt (by omega)
      · show n = rem d n
        unfold rem
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd; rw [Nat.mul_zero, Nat.sub_zero]
        · rw [subCnt_zero_of_lt (by omega)]
          rw [Nat.zero_mul, Nat.sub_zero]

/-- 主循环：每步只用减法试除，停止条件直接读商（k < d ⟺ d² > n），不用乘法算平方根。
    fuel 只为终止性（每步 d 加 2，n 步足够），不改判定。 -/
def primeAux (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d =>
      let k := (subDivMod n d).1
      let r := (subDivMod n d).2
      if r = 0 ∧ 3 ≤ k then false
      else if k < d then true
      else primeAux n fuel (d + 2)

/-- 纯减法判素（输入约定：奇 n ≥ 3）。 -/
def isPrimeSub (n : Nat) : Bool := primeAux n n 3

/-! ### 前置引理 -/

theorem dvd_imp_rem_zero {e n : Nat} (h : e ∣ n) : rem e n = 0 := by
  obtain ⟨c, rfl⟩ := h
  unfold rem
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    simp
  · rw [Nat.mul_comm e c, subCnt_mul he, Nat.sub_self]

theorem lt_of_sq_lt {a d : Nat} (h : a * a < d) : a < d := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; omega
  · have h2 : a * 1 ≤ a * a := Nat.mul_le_mul_left a ha
    have h1 : a ≤ a * a := by simpa using h2
    omega

theorem lt_of_sq_lt_sq {a d : Nat} (h : a * a < d * d) : a < d := by
  rcases Nat.lt_or_ge a d with hlt | hge
  · exact hlt
  · have h2 : d * d ≤ a * a := Nat.mul_le_mul hge hge
    omega

/-- 奇数合数必有一对 ≥ 3 的因子，且小因子平方不超过它。 -/
theorem composite_odd_factor {n : Nat} (hodd : n % 2 = 1) (hc : IsCompositeSub n) :
    ∃ a b : Nat, 3 ≤ a ∧ 3 ≤ b ∧ a ≤ b ∧ n = a * b := by
  obtain ⟨k, m, hk, hm, hn⟩ := (compositeSub_iff_mul n).mp hc
  have hm3 : 3 ≤ m := by
    have ho : m % 2 = 1 := by
      have : (k * m) % 2 = 1 := by rw [← hn]; exact hodd
      exact odd_of_mul_right this
    rcases mod_two_cases m with h0 | h1
    · omega
    · omega
  rcases Nat.le_total k m with h | h
  · exact ⟨k, m, hk, hm3, h, hn⟩
  · exact ⟨m, k, hm3, hk, h, by rw [hn, Nat.mul_comm]⟩

/-! ### 循环正确性（正向：返回 true ⇒ 不是合数） -/

theorem primeAux_forward (n : Nat) (hodd : n % 2 = 1) :
    ∀ fuel d, 3 ≤ d → d % 2 = 1 → n < d + 2 * fuel →
      (∀ e, 3 ≤ e → e < d → ¬ (rem e n = 0 ∧ 3 ≤ subCnt e n)) →
      primeAux n fuel d = true → ¬ IsCompositeSub n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd3 hdodd hfuel hinv h hc
    obtain ⟨a, b, ha3, hb3, hab, hn⟩ := composite_odd_factor hodd hc
    have haa : a * a ≤ n := by rw [hn]; exact Nat.mul_le_mul_left a hab
    have haa2 : a * a < d := by omega
    have halt : a < d := lt_of_sq_lt haa2
    exact hinv a ha3 halt ⟨dvd_imp_rem_zero ⟨b, hn⟩, by
      rw [hn, Nat.mul_comm a b, subCnt_mul (by omega)]
      exact hb3⟩
  | succ fuel ih =>
    intro d hd3 hdodd hfuel hinv h hc
    have hunf : primeAux n (fuel + 1) d =
        (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
         else if subCnt d n < d then true
         else primeAux n fuel (d + 2)) := by
      simp only [primeAux, subDivMod_eq, Prod.fst, Prod.snd]
    rw [hunf] at h
    by_cases h1 : rem d n = 0 ∧ 3 ≤ subCnt d n
    · rw [if_pos h1] at h; exact absurd h (by decide)
    · rw [if_neg h1] at h
      by_cases h2 : subCnt d n < d
      · rw [if_pos h2] at h
        obtain ⟨a, b, ha3, hb3, hab, hn⟩ := composite_odd_factor hodd hc
        have haa : a * a ≤ n := by rw [hn]; exact Nat.mul_le_mul_left a hab
        have hspec := subCnt_spec (m := d) (r := n) (by omega : 0 < d)
        have hrlt : rem d n < d := rem_lt (by omega) n
        have hle : subCnt d n * d + d ≤ d * d := by
          have h3 : subCnt d n + 1 ≤ d := by omega
          have h4 : (subCnt d n + 1) * d ≤ d * d := Nat.mul_le_mul_right d h3
          rwa [Nat.succ_mul] at h4
        have haa2 : a * a < d * d := by omega
        have halt : a < d := lt_of_sq_lt_sq haa2
        exact hinv a ha3 halt ⟨dvd_imp_rem_zero ⟨b, hn⟩, by
          rw [hn, Nat.mul_comm a b, subCnt_mul (by omega)]
          exact hb3⟩
      · rw [if_neg h2] at h
        have hinv' : ∀ e, 3 ≤ e → e < d + 2 → ¬ (rem e n = 0 ∧ 3 ≤ subCnt e n) := by
          intro e he3 helt
          rcases Nat.lt_or_ge e d with hlt | hge
          · exact hinv e he3 hlt
          · by_cases hed : e = d
            · subst hed; exact h1
            · have hee : e = d + 1 := by omega
              subst hee
              rintro ⟨hr, _⟩
              have hdvd : d + 1 ∣ n := by
                refine ⟨subCnt (d + 1) n, ?_⟩
                have hs : n = subCnt (d + 1) n * (d + 1) + rem (d + 1) n :=
                  (subCnt_spec (m := d + 1) (r := n) (by omega)).1
                calc n = subCnt (d + 1) n * (d + 1) + rem (d + 1) n := hs
                  _ = subCnt (d + 1) n * (d + 1) := by rw [hr, Nat.add_zero]
                  _ = (d + 1) * subCnt (d + 1) n := Nat.mul_comm _ _
              obtain ⟨c, hc'⟩ := hdvd
              have hoddn : ((d + 1) * c) % 2 = 1 := by rw [← hc']; exact hodd
              have hd1 : (d + 1) % 2 = 0 := by
                have h := Nat.add_mod d 1 2
                rw [hdodd] at h
                rw [h]
              have hm := Nat.mul_mod (d + 1) c 2
              rw [hoddn, hd1] at hm
              simp at hm
        exact ih (d + 2) (by omega) (odd_add_two hdodd) (by omega) hinv' h hc

/-! ### 循环正确性（反向：不是合数 ⇒ 返回 true） -/

theorem primeAux_backward (n : Nat) :
    ∀ fuel d, 3 ≤ d → n < d + 2 * fuel → ¬ IsCompositeSub n →
      primeAux n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _ _ _; rfl
  | succ fuel ih =>
    intro d hd3 hfuel hnc
    have hunf : primeAux n (fuel + 1) d =
        (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
         else if subCnt d n < d then true
         else primeAux n fuel (d + 2)) := by
      simp only [primeAux, subDivMod_eq, Prod.fst, Prod.snd]
    rw [hunf]
    by_cases h1 : rem d n = 0 ∧ 3 ≤ subCnt d n
    · rw [if_pos h1]
      exact absurd ((compositeSub_mulFree n).mpr
        ⟨d, by omega, h1.2, by rw [modBySub_eq_rem (by omega : 0 < d)]; exact h1.1⟩) hnc
    · rw [if_neg h1]
      by_cases h2 : subCnt d n < d
      · rw [if_pos h2]
      · rw [if_neg h2]
        exact ih (d + 2) (by omega) (by omega) hnc

/-! ### 主定理 -/

/-- **判定正确**：奇 n ≥ 3 时，纯减法循环说"质数" ⟺ 它真不是合数。
    输入契约可放宽到全部奇数：5 结尾的数它照样判对（d=5 那一轮归零）。 -/
theorem isPrimeSub_correct {n : Nat} (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    isPrimeSub n = true ↔ ¬ IsCompositeSub n := by
  unfold isPrimeSub
  constructor
  · exact primeAux_forward n hodd n 3 (by decide) (by decide) (by omega)
      (by intro e he3 helt; omega)
  · intro hnc
    exact primeAux_backward n n 3 (by decide) (by omega) hnc

/-! ### 钉死的边界表：逐例由定理推出，不靠 trustworthy 的"我算过" -/

theorem seven_not_composite : ¬ IsCompositeSub 7 := by
  intro h
  obtain ⟨k, m, hk, hm, hn⟩ := (compositeSub_iff_mul 7).mp h
  have hm2 : m ≤ 2 := by
    rcases Nat.lt_or_ge 2 m with hlt | hge
    · have : 3 * 3 ≤ k * m := Nat.mul_le_mul hk (by omega : 3 ≤ m)
      omega
    · exact hge
  have hm2' : m = 2 := by omega
  subst hm2'
  omega

theorem nine_composite : IsCompositeSub 9 :=
  mul_imp_compositeSub (k := 3) (m := 3) (by decide) (by decide) rfl

theorem fifteen_composite : IsCompositeSub 15 :=
  mul_imp_compositeSub (k := 3) (m := 5) (by decide) (by decide) rfl

theorem twentyOne_composite : IsCompositeSub 21 :=
  mul_imp_compositeSub (k := 3) (m := 7) (by decide) (by decide) rfl

theorem twentyFive_composite : IsCompositeSub 25 :=
  mul_imp_compositeSub (k := 5) (m := 5) (by decide) (by decide) rfl

theorem oneTwentyOne_composite : IsCompositeSub 121 :=
  mul_imp_compositeSub (k := 11) (m := 11) (by decide) (by decide) rfl

theorem isPrimeSub_verdict_false {n : Nat} (hn3 : 3 ≤ n) (hodd : n % 2 = 1)
    (hc : IsCompositeSub n) : isPrimeSub n = false := by
  have h : isPrimeSub n ≠ true := fun ht => ((isPrimeSub_correct hn3 hodd).mp ht) hc
  cases hb : isPrimeSub n with
  | false => rfl
  | true => exact absurd hb h

theorem isPrimeSub_verdict_true {n : Nat} (hn3 : 3 ≤ n) (hodd : n % 2 = 1)
    (hc : ¬ IsCompositeSub n) : isPrimeSub n = true :=
  (isPrimeSub_correct hn3 hodd).mpr hc

example : isPrimeSub 3 = true := isPrimeSub_verdict_true (by decide) (by decide) three_not_composite
example : isPrimeSub 7 = true := isPrimeSub_verdict_true (by decide) (by decide) seven_not_composite
example : isPrimeSub 11 = true := isPrimeSub_verdict_true (by decide) (by decide) eleven_not_composite
example : isPrimeSub 13 = true := isPrimeSub_verdict_true (by decide) (by decide) thirteen_not_composite
example : isPrimeSub 9 = false := isPrimeSub_verdict_false (by decide) (by decide) nine_composite
example : isPrimeSub 15 = false := isPrimeSub_verdict_false (by decide) (by decide) fifteen_composite
example : isPrimeSub 21 = false := isPrimeSub_verdict_false (by decide) (by decide) twentyOne_composite
example : isPrimeSub 25 = false := isPrimeSub_verdict_false (by decide) (by decide) twentyFive_composite
example : isPrimeSub 121 = false := isPrimeSub_verdict_false (by decide) (by decide) oneTwentyOne_composite

#print axioms O14.subDivMod_eq
#print axioms O14.isPrimeSub_correct
#print axioms O14.composite_odd_factor
#print axioms O14.dvd_imp_rem_zero
/-! ## 补丁区 III：执行层去掉 `%`，并把槽位层立起来 -/

/-- 奇性谓词，纯减法：反复减 2 剩 1。类型里不出现 `%`。 -/
def IsOddSub (n : Nat) : Prop := modBySub 2 n = 1

theorem mod_two_add_one (a : Nat) (h : a % 2 = 0) : (a + 1) % 2 = 1 := by
  have hh := Nat.add_mod a 1 2
  rw [h] at hh
  rw [hh]

/-- 减法奇性 ⇒ 标准奇性（这是规范层的桥，只用于证明，不进算子）。 -/
theorem isOddSub_imp {n : Nat} (h : IsOddSub n) : n % 2 = 1 := by
  have hr : rem 2 n = 1 := by
    rw [← modBySub_eq_rem (by decide : 0 < 2)]; exact h
  have hs : n = subCnt 2 n * 2 + 1 := by
    have h1 := (subCnt_spec (m := 2) (r := n) (by decide : 0 < 2)).1
    rw [hr] at h1
    exact h1
  have hm : subCnt 2 n * 2 % 2 = 0 := by
    rw [Nat.mul_mod]
    have h20 : 2 % 2 = 0 := by decide
    rw [h20, Nat.mul_zero, Nat.zero_mod]
  rw [hs]
  exact mod_two_add_one _ hm

/-- **执行层版本**：前提里没有 `%`，只有 `IsOddSub`（减法余数）。
    这是真正"类型里也不出现非减法谓词"的那条。 -/
theorem isPrimeSub_correct_sub {n : Nat} (hn3 : 3 ≤ n) (hodd : IsOddSub n) :
    isPrimeSub n = true ↔ ¬ IsCompositeSub n :=
  isPrimeSub_correct hn3 (isOddSub_imp hodd)

/-! ### 槽位层：两项 / 三项，互异只属于三层 -/

/-- 两项层（Euler 版）：两个素数 ≥ 2 相加，**允许相等**。 -/
def Goldbach2 (E : Nat) : Prop := ∃ P Q : Nat, 2 ≤ P ∧ 2 ≤ Q ∧ E = P + Q

/-- 两项层 + 两两互异。 -/
def Goldbach2Ne (E : Nat) : Prop := ∃ P Q : Nat, 2 ≤ P ∧ 2 ≤ Q ∧ P ≠ Q ∧ E = P + Q

theorem goldbach2_four : Goldbach2 4 := ⟨2, 2, by decide, by decide, by decide⟩
/-- **4 是例外，但不是"边角"，是互异筛子下移到两项层的直接代价**：4 只能 2+2。 -/
theorem four_needs_repeat : ¬ Goldbach2Ne 4 := by
  rintro ⟨P, Q, hP, hQ, hne, heq⟩
  have hP2 : P = 2 := by omega
  have hQ2 : Q = 2 := by omega
  exact hne (by rw [hP2, hQ2])

/-- **反手一刀**：6 = 2 + 4 满足"两项互异"，但 4 是合数。
    所以"两项互异"既杀掉真解（4=2+2），又放行假解（6=2+4）——
    它根本不是质数判据，只能当三槽层的筛子。 -/
theorem six_false_distinct : Goldbach2Ne 6 :=
  ⟨2, 4, by decide, by decide, by decide, by decide⟩

/-- 6 唯一的两素数写法 3+3 是不互异的：`Goldbach2 6` 靠 3+3。 -/
theorem six_is_three_three : Goldbach2 6 := ⟨3, 3, by decide, by decide, by decide⟩

theorem eight_distinct : Goldbach2Ne 8 := ⟨3, 5, by decide, by decide, by decide, by decide⟩
theorem ten_distinct : Goldbach2Ne 10 := ⟨3, 7, by decide, by decide, by decide, by decide⟩

/-- 三项层（原始哥德巴赫）：三项两两互异；退化支 R=0 就是"两项 + 空槽"。 -/
theorem nine_three_slots : Goldbach3 9 := by
  left
  exact ⟨1, 3, 5, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide⟩, by decide⟩

theorem eleven_three_slots : Goldbach3 11 := by
  left
  exact ⟨1, 3, 7, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide⟩, by decide⟩

/-- **在你的域里，4 不是例外**：1 + 3 + 0 就够（1 可当项，0 是空槽）。
    4 的"例外"只出现在"两项皆 ≥2"的欧拉版里 —— 见 `four_needs_repeat`。 -/
theorem four_no_exception_in_domain : Goldbach3 4 := by
  right
  exact ⟨1, 3, by decide, by decide, by decide, by decide⟩
/-! ## 补丁区 IV：槽位层，谓词全部减法定义 -/

/-- 槽位项，纯减法：1，或奇数 ≥ 3。定义里没有 `%`、没有 `*`。 -/
def TermSub (p : Nat) : Prop := p = 1 ∨ (3 ≤ p ∧ IsOddSub p)

/-- 三项互异支：E = P+Q+R，三项都是减法项，两两互异。 -/
def Goldbach3N (E : Nat) : Prop :=
  ∃ P Q R : Nat, TermSub P ∧ TermSub Q ∧ TermSub R ∧ PairwiseNe P Q R ∧ E = P + Q + R

/-- 空槽退化支：E = P+Q+0，R 是空槽（不要求互异，否则 4=2+2 会被误杀）。 -/
def Goldbach3Z (E : Nat) : Prop :=
  ∃ P Q : Nat, TermSub P ∧ TermSub Q ∧ E = P + Q + 0

def Goldbach3S (E : Nat) : Prop := Goldbach3N E ∨ Goldbach3Z E

/-! ### 具体数的减法余数（拿定义一步步展开，不用 decide） -/

theorem modBySub_two_three : modBySub 2 3 = 1 := by
  rw [modBySub_step (by decide) (by decide), modBySub_stop (by decide)]

theorem modBySub_two_four : modBySub 2 4 = 0 := by
  rw [modBySub_step (by decide) (by decide), modBySub_step (by decide) (by decide),
      modBySub_stop (by decide)]

theorem modBySub_two_five : modBySub 2 5 = 1 := by
  rw [modBySub_step (by decide) (by decide), modBySub_step (by decide) (by decide),
      modBySub_stop (by decide)]

theorem modBySub_two_seven : modBySub 2 7 = 1 := by
  rw [modBySub_step (by decide) (by decide), modBySub_step (by decide) (by decide),
      modBySub_step (by decide) (by decide), modBySub_stop (by decide)]

/-! ### 槽位项的三条硬性质 -/

theorem term_ge_one {p : Nat} (h : TermSub p) : 1 ≤ p := by
  rcases h with h1 | ⟨h3, _⟩
  · omega
  · omega

/-- 2 不是槽位项：它既不是 1，也不满足 3 ≤ p。所以偶数层里 2 天然出局。 -/
theorem term_ne_two {p : Nat} (h : TermSub p) : p ≠ 2 := by
  rintro rfl
  rcases h with h1 | ⟨h3, _⟩
  · omega
  · omega

/-- 4 不是槽位项：4 ≥ 3 但 `modBySub 2 4 = 0`，不是奇数。这条靠减法余数算出来。 -/
theorem term_ne_four {p : Nat} (h : TermSub p) : p ≠ 4 := by
  rintro rfl
  rcases h with h1 | ⟨h3, ho⟩
  · omega
  · unfold IsOddSub at ho
    rw [modBySub_two_four] at ho
    omega

theorem term_three : TermSub 3 := Or.inr ⟨by decide, modBySub_two_three⟩
theorem term_five : TermSub 5 := Or.inr ⟨by decide, modBySub_two_five⟩
theorem term_seven : TermSub 7 := Or.inr ⟨by decide, modBySub_two_seven⟩

/-! ### 三项互异的最小值：所有载体都没问题，才轮到 9 -/

theorem three_distinct_ge_nine {p q r : Nat}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (npq : p ≠ q) (nqr : q ≠ r) (npr : p ≠ r)
    (tp : p ≠ 2) (tq : q ≠ 2) (tr : r ≠ 2)
    (fp : p ≠ 4) (fq : q ≠ 4) (fr : r ≠ 4) : 9 ≤ p + q + r := by
  rcases Nat.lt_or_ge (p + q + r) 9 with hlt | hge
  · omega
  · exact hge

theorem three_slot_min {E : Nat} (h : Goldbach3N E) : 9 ≤ E := by
  obtain ⟨P, Q, R, hP, hQ, hR, hne, he⟩ := h
  unfold PairwiseNe at hne
  obtain ⟨npq, nqr, npr⟩ := hne
  have h9 := three_distinct_ge_nine (term_ge_one hP) (term_ge_one hQ) (term_ge_one hR)
    npq nqr npr (term_ne_two hP) (term_ne_two hQ) (term_ne_two hR)
    (term_ne_four hP) (term_ne_four hQ) (term_ne_four hR)
  omega

/-- 下限判定：8 及以下不可能有三项互异表示。 -/
theorem no_three_slot_below_nine {E : Nat} (h : E < 9) : ¬ Goldbach3N E := by
  intro hN
  have := three_slot_min hN
  omega

/-! ### 逐例进内核（全部用减法项） -/

theorem nine_in_N : Goldbach3N 9 := by
  refine ⟨1, 3, 5, ?_, ?_, term_five, ⟨by decide, by decide, by decide⟩, by decide⟩
  · exact Or.inl rfl
  · exact term_three

theorem eleven_in_N : Goldbach3N 11 := by
  refine ⟨1, 3, 7, ?_, term_three, term_seven, ⟨by decide, by decide, by decide⟩, by decide⟩
  exact Or.inl rfl

theorem thirteen_in_N : Goldbach3N 13 := by
  refine ⟨1, 5, 7, ?_, term_five, term_seven, ⟨by decide, by decide, by decide⟩, by decide⟩
  exact Or.inl rfl

theorem two_in_Z : Goldbach3Z 2 :=
  ⟨1, 1, Or.inl rfl, Or.inl rfl, by decide⟩

theorem four_in_Z : Goldbach3Z 4 :=
  ⟨1, 3, Or.inl rfl, term_three, by decide⟩

theorem six_in_Z : Goldbach3Z 6 :=
  ⟨1, 5, Or.inl rfl, term_five, by decide⟩

/-- 3 在空槽支里没有表示：3 = P+Q，两项都 ≥1，立刻逼出 2，而 2 不是槽位项。 -/
theorem three_not_in_Z : ¬ Goldbach3Z 3 := by
  rintro ⟨P, Q, hP, hQ, he⟩
  have h1 := term_ge_one hP
  have h2 := term_ge_one hQ
  rcases Nat.lt_or_ge P 2 with hlt | hge
  · have : P = 1 := by omega
    have : Q = 2 := by omega
    exact term_ne_two hQ this
  · have : Q = 1 := by omega
    have : P = 2 := by omega
    exact term_ne_two hP this

/-- **构造性存在的准确形状**：存在一个函数，它满足等价式。
    这是"有这么一个东西"，不是"减法纲领被机器批准"。 -/
theorem subtraction_path_exists :
    ∃ D : Nat → Bool, ∀ n : Nat, 3 ≤ n → IsOddSub n → (D n = true ↔ ¬ IsCompositeSub n) :=
  ⟨isPrimeSub, fun n hn ho => isPrimeSub_correct_sub hn ho⟩
/-! ## 补丁区 V：两支的关系、0 的地位、范围声明

  元层级声明（人工审计，不是内核定理）：
  "定义体只用 `-` / `+1` / 递归"这句话靠人眼看定义，内核不为它作证。
  内核作证的只有 `subtraction_path_exists` 那个存在命题。
-/

/-! ### 0 的地位：不进 TermSub，只在 R 槽当占位 -/

theorem term_ne_zero {p : Nat} (h : TermSub p) : p ≠ 0 := by
  have := term_ge_one h
  omega

theorem zero_not_term : ¬ TermSub 0 := by
  intro h
  have h1 := term_ge_one h
  omega

/-- **1+3+0 与 1+3 是同一个对象**：`+0` 只是把 R 槽的退化显式写出来，
    在 Lean 里 `E = P + Q + 0` 与 `E = P + Q` 定义性相等（`Nat.add_zero`）。
    因此"4 过关"不是靠偷偷塞了一个项，是靠显式承认 R 槽为空。 -/
theorem Z_iff_two (E : Nat) :
    Goldbach3Z E ↔ ∃ P Q : Nat, TermSub P ∧ TermSub Q ∧ E = P + Q := by
  constructor
  · rintro ⟨P, Q, hP, hQ, he⟩
    exact ⟨P, Q, hP, hQ, by rw [he, Nat.add_zero]⟩
  · rintro ⟨P, Q, hP, hQ, he⟩
    exact ⟨P, Q, hP, hQ, by rw [he, Nat.add_zero]⟩

/-! ### 两支按奇偶分家：交集为空 -/

theorem term_odd {p : Nat} (h : TermSub p) : p % 2 = 1 := by
  rcases h with h1 | ⟨h3, ho⟩
  · rw [h1]
  · exact isOddSub_imp ho

theorem z_is_even {E : Nat} (h : Goldbach3Z E) : E % 2 = 0 := by
  obtain ⟨P, Q, hP, hQ, he⟩ := h
  have hp := term_odd hP
  have hq := term_odd hQ
  have hpq : (P + Q) % 2 = 0 := by
    rw [Nat.add_mod, hp, hq]
  rw [he, Nat.add_zero]
  exact hpq

theorem n_is_odd {E : Nat} (h : Goldbach3N E) : E % 2 = 1 := by
  obtain ⟨P, Q, R, hP, hQ, hR, hne, he⟩ := h
  have hp := term_odd hP
  have hq := term_odd hQ
  have hr := term_odd hR
  have hpq : (P + Q) % 2 = 0 := by
    rw [Nat.add_mod, hp, hq]
  rw [he, Nat.add_mod, hpq, hr]

/-- **两支交集为空**：N 支的 E 必奇，Z 支的 E 必偶。谁也不包含谁。 -/
theorem N_Z_disjoint {E : Nat} : ¬ (Goldbach3N E ∧ Goldbach3Z E) := by
  rintro ⟨hN, hZ⟩
  have h1 := n_is_odd hN
  have h0 := z_is_even hZ
  omega

/-- Z 不是 N 的子集（反例 2：Z 有，N 没有）。 -/
theorem Z_not_subset_N : Goldbach3Z 2 ∧ ¬ Goldbach3N 2 := by
  refine ⟨two_in_Z, ?_⟩
  intro h
  have := three_slot_min h
  omega

/-- N 不是 Z 的子集（反例 9：N 有，Z 没有——9 是奇数，Z 只出偶数）。 -/
theorem N_not_subset_Z : Goldbach3N 9 ∧ ¬ Goldbach3Z 9 := by
  refine ⟨nine_in_N, ?_⟩
  intro h
  have := z_is_even h
  omega

/-! ### 3 / 5 / 7 两支都没有；2 / 4 / 6 / 8 在 Z 支 -/

/-- **3 在三项支里也没有**：三项互异最小和是 9，3 直接出局。 -/
theorem three_not_in_N : ¬ Goldbach3N 3 := by
  intro h
  have := three_slot_min h
  omega

theorem three_in_neither : ¬ Goldbach3S 3 := by
  rintro (hN | hZ)
  · exact three_not_in_N hN
  · exact three_not_in_Z hZ

/-- 5 两支都没有：奇数 ⇒ 不在 Z；小于 9 ⇒ 不在 N。 -/
theorem five_in_neither : ¬ Goldbach3S 5 := by
  rintro (hN | hZ)
  · have := three_slot_min hN; omega
  · have := z_is_even hZ; omega

/-- 7 同理。 -/
theorem seven_in_neither : ¬ Goldbach3S 7 := by
  rintro (hN | hZ)
  · have := three_slot_min hN; omega
  · have := z_is_even hZ; omega

theorem eight_in_Z : Goldbach3Z 8 :=
  ⟨1, 7, Or.inl rfl, term_seven, by decide⟩

/-- 8 不在 N 支：小于 9。 -/
theorem eight_not_in_N : ¬ Goldbach3N 8 := no_three_slot_below_nine (by omega)

/-! ### 两项互异筛：用途是否决，不是放行 -/

/-- **两项互异筛废了**：它杀掉真解（4 = 2+2 被踢），又放行假解（6 = 2+4，4 是合数）。
    所以它不是质数判据的弱化版，它根本不是同一类东西。 -/
theorem ne_filter_broken : (¬ Goldbach2Ne 4) ∧ Goldbach2Ne 6 :=
  ⟨four_needs_repeat, six_false_distinct⟩

/-! ### 范围声明（写进类型旁边的注释，不是定理）

  TermSub 的域是 `1` 与"奇数 ≥ 3"，**不含 2**。
  因此本文件所有槽位定理都不覆盖任何含 2 的分解：
  2+2、3+3 里的 2、7 = 2+2+3、6 = 2+2+2，全部不可表达。
  这是范围收窄，不是遗漏；完整三元哥德巴赫不在本文件内。
-/
/-! ## 补丁区 VI：自查、域的历史坐标、以及那个永久缺角的正式结论 -/

/-- 自查：6 = 3+3 在 Z 支也成立（Z 支不要求互异）。前面写的 1+5 不是唯一见证，
    两条见证同时存在，不是遗漏。 -/
theorem six_three_three_in_Z : Goldbach3Z 6 :=
  ⟨3, 3, term_three, term_three, by decide⟩

/-- **域的历史坐标**：TermSub ⊆ {1} ∪ {奇数 ≥ 3}。
    这正是 Goldbach 1742-06-07 页边注用的约定（当时 1 算素数），减掉 {2}。
    现代约定是踢掉 1、收进 2；我们这套是踢掉 2、收进 1 —— 两者互为镜像，各少一个端点。 -/
theorem term_in_original_convention {p : Nat} (h : TermSub p) :
    p = 1 ∨ (3 ≤ p ∧ p % 2 = 1) := by
  rcases h with h1 | ⟨h3, ho⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h3, isOddSub_imp ho⟩

/-! ### 永久缺角：正式结论（不是 n/a，是决定）

  本文件工作在 `Nat` 上：

  · 负数不在讨论范围。`1 - (-1) = 2`、`-1 - -1 + 3 = 3`、`1 - -1 + 0 = 2`
    这三条算式在 `Nat` 里**不可表达**（截断减法里 `1 - 1 = 0`，不是 `1 - (-1) = 2`）。
  · `TermSub` 不含 2，这是永久缺口，不是待补项。给 2 一个除法侧身份等于把乘法请回来，
    前面 1030 行的减法纯粹性就白守了。
  · 因此：4 = 2+2、5 = 2+3、7 = 2+2+3、9 = 2+2+5 在本文件里全部不可表达。

  这是设计选择，不是遗漏。换到 `Int` 的代价：`modBySub` 定义体要重写
  （截断减法没了），`isPrimeSub` 的终止性证明要重做，`subtraction_path_exists`
  的见证要重新证 —— 那已不是补分支，是换地基。
-/
/-! ## 补丁区 VII：停机界长在状态里（SelfBounding 的类定义与实例）

  上一轮的注释"fuel 只为终止性、不改判定"在这里变成定理。分三步：
  1. `StopsAt n d`：停机谓词只吃状态 `(n, d)`，**类型里没有 fuel**；
  2. 它等价于 `n < d * d`（`sq_stop_iff`），即它是"正确的那个停"，不是随便一个停；
  3. 一旦 `StopsAt` 成立，任何燃料量（含 0）都给出同一答案。
-/

/-- 停机谓词：只看状态，不看燃料。 -/
def StopsAt (n d : Nat) : Prop := subCnt d n < d

/-- 停机是"商小于除数"，商由减法算出来。 -/
theorem stopsAt_iff_quot (n d : Nat) : StopsAt n d ↔ subCnt d n < d := Iff.rfl

/-- 停机等价于 `d² > n`：停得对，而且没有算平方根。 -/
theorem stopsAt_iff_sq {n d : Nat} (hd : 0 < d) : StopsAt n d ↔ n < d * d := by
  constructor
  · intro h1
    rcases Nat.lt_or_ge n (d * d) with h | h
    · exact h
    · exact absurd ((sq_stop_iff (d := d) (N := n) hd).mp h) (Nat.not_le.mpr h1)
  · intro h2
    rcases Nat.lt_or_ge (subCnt d n) d with h | h
    · exact h
    · exact absurd ((sq_stop_iff (d := d) (N := n) hd).mpr h) (Nat.not_le.mpr h2)

/-- **停机后燃料无关**：`StopsAt` 一旦成立且这一轮没有抓到因子，
    那么燃料取 0、1、任意值，返回的都是 `true`。这不是"燃料够用就行"，
    是"在这个状态上根本没有燃料这个概念"。 -/
theorem primeAux_at_stop (n d : Nat) (hs : StopsAt n d)
    (hfac : ¬ (rem d n = 0 ∧ 3 ≤ subCnt d n)) :
    ∀ fuel, primeAux n fuel d = true := by
  have hsq : subCnt d n < d := hs
  intro fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      have hunf : primeAux n (fuel + 1) d =
          (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
           else if subCnt d n < d then true
           else primeAux n fuel (d + 2)) := by
        simp only [primeAux, subDivMod_eq, Prod.fst, Prod.snd]
      rw [hunf, if_neg hfac, if_pos hsq]

/-- 反向：返回 false 一定抓到了因子，即 n 真合数（不依赖 n 的奇偶）。 -/
theorem primeAux_false_imp_composite (n : Nat) :
    ∀ fuel d, 3 ≤ d → primeAux n fuel d = false → IsCompositeSub n := by
  intro fuel
  induction fuel with
  | zero =>
      intro d _ h
      have h0 : primeAux n 0 d = true := rfl
      rw [h0] at h
      exact absurd h (by decide)
  | succ fuel ih =>
      intro d hd3 h
      have hunf : primeAux n (fuel + 1) d =
          (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
           else if subCnt d n < d then true
           else primeAux n fuel (d + 2)) := by
        simp only [primeAux, subDivMod_eq, Prod.fst, Prod.snd]
      rw [hunf] at h
      by_cases h1 : rem d n = 0 ∧ 3 ≤ subCnt d n
      · rw [if_pos h1] at h
        exact (compositeSub_mulFree n).mpr
          ⟨d, by omega, h1.2,
           by rw [modBySub_eq_rem (by omega : 0 < d)]; exact h1.1⟩
      · rw [if_neg h1] at h
        by_cases h2 : subCnt d n < d
        · rw [if_pos h2] at h
          exact absurd h (by decide)
        · rw [if_neg h2] at h
          exact ih (d + 2) (by omega) h

/-- **燃料无关（弱读法正式版）**：只要燃料超过 `n/2` 步的阈值，
    答案就固定了，和 `isPrimeSub n` 用的 fuel = n 一致。 -/
theorem primeAux_fuel_irrelevant {n : Nat} (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    ∀ fuel, n < 3 + 2 * fuel → primeAux n fuel 3 = primeAux n n 3 := by
  intro fuel hf
  by_cases hv : primeAux n fuel 3 = true
  · have hnc : ¬ IsCompositeSub n :=
      primeAux_forward n hodd fuel 3 (by decide) (by decide) (by omega)
        (by intro e he3 helt; omega) hv
    have h2 : primeAux n n 3 = true := primeAux_backward n n 3 (by decide) (by omega) hnc
    rw [hv, h2]
  · have hvf : primeAux n fuel 3 = false := by
      cases hh : primeAux n fuel 3 with
      | true => exact absurd hh hv
      | false => rfl
    have hc : IsCompositeSub n := primeAux_false_imp_composite n fuel 3 (by decide) hvf
    have hne : primeAux n n 3 ≠ true :=
      fun ht => ((isPrimeSub_correct hn3 hodd).mp ht) hc
    have h2 : primeAux n n 3 = false := by
      cases hh : primeAux n n 3 with
      | true => exact absurd hh hne
      | false => rfl
    rw [hvf, h2]

/-! ### 类定义：`SelfBoundedOn` 与 `NeedsExternalBound`

  这两个定义里 `B` 出现与否是全部内容：
  · `SelfBoundedOn dom D P`：域内每个 n 都对，**类型里没有 B**；
  · `NeedsExternalBound dom D P`：存在一个 B，域内 n ≤ B 时对，B 之外必错。
  域限制（`3 ≤ n ∧ IsOddSub n`）是**输入契约**，写在函数类型左边；
  它不是"我们只在 n ≤ B 上担保"，后者才是借外部界。
-/

/-- 自带上界：域内一律正确，不设任何范围常数。 -/
def SelfBoundedOn (dom : Nat → Prop) (D : Nat → Bool) (P : Nat → Prop) : Prop :=
  ∀ n, dom n → (D n = true ↔ P n)

/-- 借外部界：只在 `n ≤ B` 上正确，且界外必然给出错误答案。 -/
def NeedsExternalBound (dom : Nat → Prop) (D : Nat → Bool) (P : Nat → Prop) : Prop :=
  ∃ B, (∀ n, dom n → n ≤ B → (D n = true ↔ P n)) ∧
       ∃ n, dom n ∧ B < n ∧ D n = true ∧ ¬ P n

/-- 自带上界的判据，对任何 B 都仍然是正确的（界不是它的组成部分）。 -/
theorem selfBounded_implies_bounded {dom : Nat → Prop} {D : Nat → Bool} {P : Nat → Prop}
    (h : SelfBoundedOn dom D P) :
    ∀ B n, dom n → n ≤ B → (D n = true ↔ P n) :=
  fun _ n hd _ => h n hd

/-- **两类互斥**：借了外部界的判据，不可能是自带上界的判据。
    这条让 `SelfBoundedOn` 不是一个谁都满足的花名。 -/
theorem not_both {dom : Nat → Prop} {D : Nat → Bool} {P : Nat → Prop}
    (h : NeedsExternalBound dom D P) : ¬ SelfBoundedOn dom D P := by
  obtain ⟨B, _, n, hd, _, hD, hP⟩ := h
  intro hS
  exact hP ((hS n hd).mp hD)

/-- **实例**：`isPrimeSub` 属于自带上界类。类型里没有 B，也没有 fuel。 -/
theorem isPrimeSub_selfBounded :
    SelfBoundedOn (fun n => 3 ≤ n ∧ IsOddSub n) isPrimeSub (fun n => ¬ IsCompositeSub n) :=
  fun n h => isPrimeSub_correct_sub h.1 h.2

/-- 形式的反向见证（玩具级）：`n ≤ 100` 的判据在 `n < 100` 上看着对，
    到 `n = 100` 就错。它说明 `NeedsExternalBound` 不是空类。 -/
def boundedToy (n : Nat) : Bool := if n ≤ 100 then true else false

theorem boundedToy_eq (n : Nat) : boundedToy n = true ↔ n ≤ 100 := by
  unfold boundedToy
  by_cases h : n ≤ 100
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun hc => absurd hc (by decide), fun hp => absurd hp h⟩

theorem needsExternalBound_toy :
    NeedsExternalBound (fun _ => True) boundedToy (fun n => n < 100) := by
  refine ⟨99, ?_, 100, trivial, by decide, ?_, by decide⟩
  · intro n _ hn; rw [boundedToy_eq]; omega
  · rw [boundedToy_eq]; decide

theorem toy_not_selfBounded :
    ¬ SelfBoundedOn (fun _ => True) boundedToy (fun n => n < 100) :=
  not_both needsExternalBound_toy

/-- **不体面的事实**：燃料耗尽那一支返回 `true`。所以 fuel 不是纯脚手架，
    它是健全性参数：少给燃料，合数会被说成素数。9 是最小见证。 -/
theorem underfuel_lies : primeAux 9 0 3 = true ∧ IsCompositeSub 9 :=
  ⟨rfl, nine_composite⟩

/-! ### n/a-12：真反例搬不进内核

  真反例是 Reams 与 Helfgott 的弱哥德巴赫形式化，主定理类型为

      PlattGRH → BinaryGoldbachInput → Statement

  即 `NeedsExternalBound` 的形状（`B` = 10⁸ 的 GRH 验证 / 4·10¹⁸ 的二元验证）。
  但这个见证**不能**在本内核里构造：需要 GRH 与二元哥德巴赫的数值表，
  本文件零外部库，故标 **n/a（未测，不填零）**。
  上面那个 `boundedToy` 只是让类非空的形式见证，不冒充这个真例。

  ### 前提的性质对照（工程妥协 vs 设计决定）

  | 前提 | 性质 | 能否搬进内核 |
  |---|---|---|
  | Platt 的 GRH 到 10⁸ | 工程妥协，原则上可搬 | 可，工作量巨大 |
  | 二元哥德巴赫到 4·10¹⁸ | 工程妥协，原则上可搬 | 可，工作量巨大 |
  | `3 ≤ n`、`IsOddSub n` | 输入契约（域） | 不需要搬，是类型 |
  | `TermSub` 不含 2 | 设计决定，永久 | 不能，换 Int = 换地基 |

  前两行是"别人算过但没搬进内核"，后两行是"本系统按定义就不覆盖"。
  这不是同一种"未证"，混起来说就是拿别人的工程债抵自己的设计取舍。
-/
/-! ## 补丁区 VIII：诚实变体（耗尽不再说"素数"）与第二个实例

  `underfuel_lies` 把谎定位在一个分支上：燃料烧光那一支写死 `true`。
  变体的修法不是把它改成写死 `false` —— 那会误伤"其实已经到停点、只是燃料记到 0"
  的合法情形（7 在 fuel 0 时已满足 `StopsAt`，答 `true` 是对的）。
  正确改法是让耗尽支回答"到没到停点"：`if StopsAt n d then true else false`。
  即 fail-closed：不确定就说不，而不是说是。
-/

/-- 诚实变体：其余与原判定器逐字相同，只改耗尽支。 -/
def primeAux' (n : Nat) : Nat → Nat → Bool
  | 0, d => if subCnt d n < d then true else false
  | fuel + 1, d =>
      let k := (subDivMod n d).1
      let r := (subDivMod n d).2
      if r = 0 ∧ 3 ≤ k then false
      else if k < d then true
      else primeAux' n fuel (d + 2)

/-- **燃料够时两个判定器逐位相同**：`n < d + 2 * fuel` 是"走不到耗尽"的条件，
    它成立时耗尽支根本不被触到，所以改那一支不改结果。 -/
theorem primeAux_eq_of_short (n : Nat) :
    ∀ fuel d, 3 ≤ d → n < d + 2 * fuel → primeAux' n fuel d = primeAux n fuel d := by
  intro fuel
  induction fuel with
  | zero =>
      intro d hd h
      have h' : n < d := by omega
      have hs : subCnt d n < d := by
        rw [subCnt_zero_of_lt (m := d) (r := n) h']
        omega
      have h0 : primeAux' n 0 d = true := by
        show (if subCnt d n < d then true else false) = true
        rw [ite_eq_left hs]
      have h1 : primeAux n 0 d = true := rfl
      rw [h0, h1]
  | succ fuel ih =>
      intro d hd h
      have hunf : primeAux n (fuel + 1) d =
          (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
           else if subCnt d n < d then true
           else primeAux n fuel (d + 2)) := by
        simp only [primeAux, subDivMod_eq, Prod.fst, Prod.snd]
      have hunf' : primeAux' n (fuel + 1) d =
          (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
           else if subCnt d n < d then true
           else primeAux' n fuel (d + 2)) := by
        simp only [primeAux', subDivMod_eq, Prod.fst, Prod.snd]
      rw [hunf, hunf']
      by_cases h1 : rem d n = 0 ∧ 3 ≤ subCnt d n
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : subCnt d n < d
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2]
          exact ih (d + 2) (by omega) (by omega)

def isPrimeSub' (n : Nat) : Bool := primeAux' n n 3

/-- **改那一支不改答案**：诚实变体与原判定器是同一个函数。 -/
theorem isPrimeSub'_eq (n : Nat) : isPrimeSub' n = isPrimeSub n :=
  primeAux_eq_of_short n n 3 (by decide) (by omega)

/-- 主定理照旧成立（不过是借 `isPrimeSub'_eq` 转的）。 -/
theorem isPrimeSub'_correct {n : Nat} (hn3 : 3 ≤ n) (hodd : IsOddSub n) :
    isPrimeSub' n = true ↔ ¬ IsCompositeSub n := by
  rw [isPrimeSub'_eq]
  exact isPrimeSub_correct_sub hn3 hodd

/-- **谎没了**：9 在 fuel 0 时不再被说成素数。 -/
theorem underfuel_honest : primeAux' 9 0 3 = false := by
  have h : ¬ (subCnt 3 9 < 3) := by
    intro hs
    have h33 : (3 : Nat) * 3 = 9 := by decide
    have hh := (stopsAt_iff_sq (n := 9) (d := 3) (by decide)).mp hs
    rw [h33] at hh
    omega
  show (if subCnt 3 9 < 3 then true else false) = false
  rw [ite_eq_right h]

/-! ### 第二个实例：固定除数整除性（内部界是商，线性） -/

/-- 余数为零 ⟺ 有整数倍。 -/
theorem rem_zero_iff_dvd {m : Nat} (hm : 0 < m) :
    ∀ n, rem m n = 0 ↔ ∃ c, n = c * m := by
  intro n
  constructor
  · intro hz
    have hspec := (subCnt_spec (m := m) (r := n) hm).1
    refine ⟨subCnt m n, ?_⟩
    rw [hz, Nat.add_zero] at hspec
    exact hspec
  · rintro ⟨c, hc⟩
    rw [hc]
    unfold rem
    rw [subCnt_mul hm c, Nat.sub_self]

/-- 整除判据：反复减 `k` 直到余数小于 `k`，只读余数，不读燃料。 -/
def DivBy (k n : Nat) : Bool :=
  if modBySub k n = 0 then true else false

theorem divBy_eq_true {k n : Nat} : DivBy k n = true ↔ modBySub k n = 0 := by
  unfold DivBy
  by_cases h : modBySub k n = 0
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun hc => absurd hc (by decide), fun hp => absurd hp h⟩

/-- **第二实例**：`DivBy k` 属于自带上界类。 -/
theorem divBy_selfBounded {k : Nat} (hk : 0 < k) :
    SelfBoundedOn (fun _ => True) (DivBy k) (fun n => ∃ c, n = c * k) := by
  intro n _
  rw [divBy_eq_true, modBySub_eq_rem hk]
  exact rem_zero_iff_dvd hk n

/-- 它的内部界是**商**：步数 × k ≤ n，线性增长，与 √n 型不是同一个形状。 -/
theorem div_steps_linear {k : Nat} (hk : 0 < k) (n : Nat) : subCnt k n * k ≤ n := by
  have h := (subCnt_spec (m := k) (r := n) hk).1
  calc subCnt k n * k ≤ subCnt k n * k + rem k n := Nat.le_add_right _ _
    _ = n := h.symm

/-! ### 关于"界的增长形状"属于元层级

  内核能证的是 `div_steps_linear`（步数 × k ≤ n）与 `stopsAt_iff_sq`（d² > n 才停），
  两者是不同形状的界。但"这两个形状不同类"这句话本身不是内核定理 —— 内核里没有
  "增长形状"这个概念。标 **元层级判断**：两个实例给出线性界与平方根界，
  说明这个类至少容纳了两种不同形状；不足以说明它容纳了所有形状。
-/
/-! ## 补丁区 IX：三层起点的类型化（0、1、2 各归各位，但不进质数域）

  文档里"前质数 / 真空质数 / 战斗质数"这套说法，落到内核只做三件事：
  给三个名字、证三层互不相交、证"战斗质数 ⟺ 域内且判定器说真"。
  它**不**把 0、1、2 拉进质数域——那会把 term_ne_two 一起推翻。
-/

/-- 前质数：定义域之外，原生不可分。 -/
def PrePrime (n : Nat) : Prop := n = 0 ∨ n = 1

/-- 真空质数：2。唯一偶素数，被单独标出，不入域也不入项。 -/
def VacuumPrime (n : Nat) : Prop := n = 2

/-- 战斗质数：奇数 ≥3 且非合数。 -/
def BattlePrime (n : Nat) : Prop := 3 ≤ n ∧ IsOddSub n ∧ ¬ IsCompositeSub n

theorem prePrime_not_vacuum {n : Nat} (h : PrePrime n) : ¬ VacuumPrime n := by
  rcases h with h | h <;> unfold VacuumPrime at * <;> omega

theorem prePrime_not_battle {n : Nat} (h : PrePrime n) : ¬ BattlePrime n := by
  rcases h with h | h <;> unfold BattlePrime at * <;> omega

theorem vacuum_not_battle {n : Nat} (h : VacuumPrime n) : ¬ BattlePrime n := by
  unfold VacuumPrime BattlePrime at *; omega

/-- **接口定理**：战斗质数恰好是"域内 + 判定器说真"。
    三层分类到这一步才和 `isPrimeSub` 接上，之前只是命名。 -/
theorem battlePrime_iff_isPrimeSub {n : Nat} :
    BattlePrime n ↔ 3 ≤ n ∧ IsOddSub n ∧ isPrimeSub n = true := by
  unfold BattlePrime
  constructor
  · rintro ⟨h3, ho, hnc⟩
    exact ⟨h3, ho, (isPrimeSub_correct_sub h3 ho).mpr hnc⟩
  · rintro ⟨h3, ho, hp⟩
    exact ⟨h3, ho, (isPrimeSub_correct_sub h3 ho).mp hp⟩

/-- 2 也不进项层：真空质数不是槽位项。 -/
theorem vacuum_not_term {n : Nat} (h : VacuumPrime n) : ¬ TermSub n := by
  unfold VacuumPrime at h
  subst h
  exact fun ht => term_ne_two ht rfl

/-! 注意这条分类**不覆盖偶数 ≥4**：它们既非前质数、非真空、也非战斗
  （战斗要求奇数）。它们归 k≥3 项数层管，不归判素层管。别把"三层"读成"全体 Nat 的划分"。 -/
/-! ## 补丁区 X：阈值有形状（n/2 量级）与 fail-closed 的另一半谎

  `primeAux_eq_of_short` 的条件 `n < d + 2 * fuel` 有个代数原因：
  递归每步 `d + 2`、`fuel − 1`，所以 `d + 2 * fuel` 沿路径**恒等于**起点值 `3 + 2 * F`。
  这就是为什么它从起点成立就全程成立——不是"恰好够大"，是沿路径不变。
-/

/-- **阈值有形状**：燃料超过 `(n−3)/2`，发布的答案就与原判定器一致。
    界是 n/2 量级（乘法常数 2），不是"沿 d 累加 subCnt"那种 n·√n 量级。 -/
theorem fuel_threshold_linear {n : Nat} (hn3 : 3 ≤ n) (hodd : n % 2 = 1)
    {fuel : Nat} (hf : n < 3 + 2 * fuel) : primeAux' n fuel 3 = primeAux' n n 3 := by
  rw [primeAux_eq_of_short n fuel 3 (by decide) hf,
      primeAux_eq_of_short n n 3 (by decide) (by omega)]
  exact primeAux_fuel_irrelevant hn3 hodd fuel hf

/-- **到停点就定案**：状态一旦满足 `StopsAt` 且 n 非合数，
    那么不管还剩多少燃料（含 0），诚实变体都答 `true`。 -/
theorem primeAux'_at_stop (n d : Nat) (hs : StopsAt n d) (hnc : ¬ IsCompositeSub n) :
    ∀ fuel, primeAux' n fuel d = true := by
  have hsq : subCnt d n < d := hs
  intro fuel
  induction fuel with
  | zero =>
      show (if subCnt d n < d then true else false) = true
      rw [ite_eq_left hsq]
  | succ fuel ih =>
      have hunf : primeAux' n (fuel + 1) d =
          (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
           else if subCnt d n < d then true
           else primeAux' n fuel (d + 2)) := by
        simp only [primeAux', subDivMod_eq, Prod.fst, Prod.snd]
      rw [hunf]
      by_cases h1 : rem d n = 0 ∧ 3 ≤ subCnt d n
      · rw [ite_eq_left h1]
        exact absurd ((compositeSub_mulFree n).mpr
          ⟨d, by omega, h1.2,
           by rw [modBySub_eq_rem (by omega : 0 < d)]; exact h1.1⟩) hnc
      · rw [ite_eq_right h1, ite_eq_left hsq]

/-- **fail-closed 也撒谎，只是方向反了**：燃料不足时 11 被说成合数。
    所以 `underfuel_lies` 与这条是同一枚硬币的两面：
    原来错在"说素数"（假阳性），改成 fail-closed 后错在"说合数"（假阴性）。
    谎没有消失，只是换了朝向。这就是阈值不是优化、是正确性要求的原因。 -/
theorem underfuel_lies_other_way : primeAux' 11 0 3 = false ∧ ¬ IsCompositeSub 11 := by
  refine ⟨?_, eleven_not_composite⟩
  have h : ¬ (subCnt 3 11 < 3) := by
    intro hs
    have h9 : (3 : Nat) * 3 = 9 := by decide
    have hh := (stopsAt_iff_sq (n := 11) (d := 3) (by decide)).mp hs
    rw [h9] at hh
    omega
  show (if subCnt 3 11 < 3 then true else false) = false
  rw [ite_eq_right h]

/-! ### 精确阈值：仍标 n/a

  真正的紧阈值是 `⌈(d_stop − 3) / 2⌉`，`d_stop` = 最小的奇数 `d ≥ 3` 使 `d² > n`。
  本内核无 `Nat.find`，做不了"最小元搜索"，故精确阈值 **n/a（未证，不填零）**。
  已有的替代物是 `primeAux'_at_stop`：任何已达停点的状态，任意燃料都给 `true`。
  缺口因此从"界没有形状"缩到"缺一个最小元的搜索算子"。
-/
/-! ## 补丁区 XI：精确阈值 = 路径长度（搜索算子用现有内核构造出来）

  不造 `Nat.find`：`d_stop` 的搜索就是一个"从 3 起、每次 +2、第一次 `StopsAt` 就停"
  的结构递归，护栏用已有的守恒量上界。阈值就是它走出的步数。
-/

/-- 从 `d` 出发走到第一个停点需要几步（护栏 fuel 用完即 0）。 -/
def stepsToStop (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, d =>
      if subCnt d n < d then 0 else 1 + stepsToStop n fuel (d + 2)

/-- 从 `n, 3` 起步的路径长度：这就是那个"紧阈值"。 -/
def forceSteps (n : Nat) : Nat := stepsToStop n n 3

/-- **落点成立**：只要"把剩下的燃料全烧完也够越线"，搜索一定落在停点上。 -/
theorem stepsToStop_spec (n : Nat) :
    ∀ fuel d, subCnt (d + 2 * fuel) n < (d + 2 * fuel) →
      subCnt (d + 2 * stepsToStop n fuel d) n < (d + 2 * stepsToStop n fuel d) := by
  intro fuel
  induction fuel with
  | zero =>
      intro d h
      have h0 : stepsToStop n 0 d = 0 := rfl
      rw [h0]
      simpa using h
  | succ fuel ih =>
      intro d h
      have hunf : stepsToStop n (fuel + 1) d =
          (if subCnt d n < d then 0 else 1 + stepsToStop n fuel (d + 2)) := rfl
      rw [hunf]
      by_cases h1 : subCnt d n < d
      · rw [ite_eq_left h1]
        simpa using h1
      · rw [ite_eq_right h1]
        have hh : subCnt ((d + 2) + 2 * fuel) n < ((d + 2) + 2 * fuel) := by
          have he : (d + 2) + 2 * fuel = d + 2 * (fuel + 1) := by omega
          rw [he]; exact h
        have hrec := ih (d + 2) hh
        have he2 : (d + 2) + 2 * stepsToStop n fuel (d + 2)
            = d + 2 * (1 + stepsToStop n fuel (d + 2)) := by omega
        rw [← he2]
        exact hrec

/-- **落点最小**：步数再少一步，就还没到停点。这条才是"精确"的那一半。 -/
theorem stepsToStop_min (n : Nat) :
    ∀ fuel d, ∀ j, j < stepsToStop n fuel d →
      ¬ (subCnt (d + 2 * j) n < (d + 2 * j)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro d j hj
      have h0 : stepsToStop n 0 d = 0 := rfl
      rw [h0] at hj
      omega
  | succ fuel ih =>
      intro d j hj
      have hunf : stepsToStop n (fuel + 1) d =
          (if subCnt d n < d then 0 else 1 + stepsToStop n fuel (d + 2)) := rfl
      rw [hunf] at hj
      by_cases h1 : subCnt d n < d
      · rw [ite_eq_left h1] at hj
        omega
      · rw [ite_eq_right h1] at hj
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · subst h0
          simpa using h1
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          have hlt : j' < stepsToStop n fuel (d + 2) := by omega
          have hrec := ih (d + 2) j' hlt
          have he : (d + 2) + 2 * j' = d + 2 * (j' + 1) := by omega
          rw [he] at hrec
          exact hrec

/-- **走够路径长度就到停点**：非合数输入下，燃料只要等于路径长度（不是 n），
    判据就答 `true`。这是"阈值 = 路径长度"的充分侧，且是字面意义的路径长度。 -/
theorem primeAux'_reaches_stop (n : Nat) (hnc : ¬ IsCompositeSub n) :
    ∀ fuel d, 3 ≤ d →
      subCnt (d + 2 * stepsToStop n fuel d) n < (d + 2 * stepsToStop n fuel d) →
      primeAux' n fuel d = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro d hd hs
      have h0 : stepsToStop n 0 d = 0 := rfl
      rw [h0] at hs
      show (if subCnt d n < d then true else false) = true
      rw [ite_eq_left (by simpa using hs)]
  | succ fuel ih =>
      intro d hd hs
      have hunf : primeAux' n (fuel + 1) d =
          (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
           else if subCnt d n < d then true
           else primeAux' n fuel (d + 2)) := by
        simp only [primeAux', subDivMod_eq, Prod.fst, Prod.snd]
      rw [hunf]
      by_cases hf : rem d n = 0 ∧ 3 ≤ subCnt d n
      · rw [ite_eq_left hf]
        exact absurd ((compositeSub_mulFree n).mpr
          ⟨d, by omega, hf.2,
           by rw [modBySub_eq_rem (by omega : 0 < d)]; exact hf.1⟩) hnc
      · rw [ite_eq_right hf]
        by_cases h1 : subCnt d n < d
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1]
          have hunf2 : stepsToStop n (fuel + 1) d =
              (if subCnt d n < d then 0 else 1 + stepsToStop n fuel (d + 2)) := rfl
          rw [hunf2, ite_eq_right h1] at hs
          have he : (d + 2) + 2 * stepsToStop n fuel (d + 2)
              = d + 2 * (1 + stepsToStop n fuel (d + 2)) := by omega
          rw [← he] at hs
          exact ih (d + 2) (by omega) hs

/-- **燃料取自己的路径长度就够**：这才是"阈值 = 路径长度"的正面形态。
    条件 `StopsAt (d + 2*fuel)` 表示"把燃料全烧光也越线"，护栏由守恒量给。 -/
theorem primeAux'_at_own_steps (n : Nat) (hnc : ¬ IsCompositeSub n) :
    ∀ fuel d, 3 ≤ d →
      subCnt (d + 2 * fuel) n < (d + 2 * fuel) →
      primeAux' n (stepsToStop n fuel d) d = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro d hd hb
      have h0 : stepsToStop n 0 d = 0 := rfl
      rw [h0]
      show (if subCnt d n < d then true else false) = true
      rw [ite_eq_left (by simpa using hb)]
  | succ fuel ih =>
      intro d hd hb
      have hunf2 : stepsToStop n (fuel + 1) d =
          (if subCnt d n < d then 0 else 1 + stepsToStop n fuel (d + 2)) := rfl
      by_cases h1 : subCnt d n < d
      · rw [hunf2, ite_eq_left h1]
        show (if subCnt d n < d then true else false) = true
        rw [ite_eq_left h1]
      · rw [hunf2, ite_eq_right h1]
        have hb' : subCnt ((d + 2) + 2 * fuel) n < ((d + 2) + 2 * fuel) := by
          have he : (d + 2) + 2 * fuel = d + 2 * (fuel + 1) := by omega
          rw [he]; exact hb
        have hrec := ih (d + 2) (by omega) hb'
        have hcomm : 1 + stepsToStop n fuel (d + 2) = stepsToStop n fuel (d + 2) + 1 := by omega
        rw [hcomm]
        have hunf : primeAux' n (stepsToStop n fuel (d + 2) + 1) d =
            (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
             else if subCnt d n < d then true
             else primeAux' n (stepsToStop n fuel (d + 2)) (d + 2)) := by
          simp only [primeAux', subDivMod_eq, Prod.fst, Prod.snd]
        rw [hunf]
        by_cases hf : rem d n = 0 ∧ 3 ≤ subCnt d n
        · rw [ite_eq_left hf]
          exact absurd ((compositeSub_mulFree n).mpr
            ⟨d, by omega, hf.2,
             by rw [modBySub_eq_rem (by omega : 0 < d)]; exact hf.1⟩) hnc
        · rw [ite_eq_right hf, ite_eq_right h1]
          exact hrec

/-- **阈值 = 路径长度**（充分侧，字面成立）：
    域内非合数，燃料取 `forceSteps n` 就够，且这个数不是 n，是这条路走出来的步数。 -/
theorem isPrimeSub'_tight {n : Nat} (hn3 : 3 ≤ n) (hodd : IsOddSub n)
    (hnc : ¬ IsCompositeSub n) : primeAux' n (forceSteps n) 3 = true := by
  have hbig : subCnt (3 + 2 * n) n < 3 + 2 * n := by
    have h1 : n < 3 + 2 * n := by omega
    have h2 : 3 + 2 * n ≤ (3 + 2 * n) * (3 + 2 * n) :=
      Nat.le_mul_of_pos_right (n := 3 + 2 * n) (by omega)
    exact (stopsAt_iff_sq (n := n) (d := 3 + 2 * n) (by omega)).mpr (by omega)
  show primeAux' n (stepsToStop n n 3) 3 = true
  exact primeAux'_at_own_steps n hnc n 3 (by decide) (by simpa using hbig)

/-! ### 精确阈值**没有**喂给 not_both

  这里必须纠一处：`not_both` 咬的是 `NeedsExternalBound` 的见证，
  而精确阈值加强的是同一侧（`SelfBoundedOn`）的正例。正例再硬，也不会变成反例。
  所以 `not_both` 的牙仍然没咬过东西，缺口原封不动：
  缺的是一个 **dom 非平凡** 的 `NeedsExternalBound` 实例。
-/
/-! ## 补丁区 XII：dom 非平凡的反例（`not_both` 第一次真咬到东西）

  骨架不是玩具，是"数值验证到 B"的形状：
  `B` 以内用真判据，`B` 以外没有任何证明，只能默认答"是"。
  这正是 `PlattGRH` / `BinaryGoldbachInput` 那种"到这个数为止都验过"的判据形态。
  它的最小崩点不需要算 `subCnt`：`121` 一过 `B`，默认就把它说成素数。
-/

/-- 奇数都是减法奇性（`2k+3` 一路减 2 落到 1）。 -/
theorem modBySub_two_odd : ∀ k, modBySub 2 (2 * k + 3) = 1
  | 0 => modBySub_two_three
  | k + 1 => by
      have hstep : modBySub 2 (2 * (k + 1) + 3) = modBySub 2 (2 * k + 3) := by
        have he : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by omega
        rw [he, modBySub_step (by decide) (by omega)]
        congr 1
      rw [hstep, modBySub_two_odd k]

/-- 截断判据：`B` 以内用真判据，`B` 以外默认答"是"。 -/
def truncated (B n : Nat) : Bool := if n ≤ B then isPrimeSub n else true

theorem truncated_correct_on_bound {B n : Nat} (hn3 : 3 ≤ n) (ho : IsOddSub n)
    (hB : n ≤ B) : truncated B n = true ↔ ¬ IsCompositeSub n := by
  unfold truncated
  rw [ite_eq_left hB]
  exact isPrimeSub_correct_sub hn3 ho

/-- **反例实例**：`dom = 奇数 ≥3`（非平凡），`B = 120`，崩点 `121`。
    界内全对（继承 `isPrimeSub` 的主定理），界外默认把 121 说成素数。 -/
theorem needsExternalBound_truncated :
    NeedsExternalBound (fun n => 3 ≤ n ∧ IsOddSub n) (truncated 120)
      (fun n => ¬ IsCompositeSub n) := by
  have hodd : IsOddSub 121 := by
    have h := modBySub_two_odd 59
    have he : 2 * 59 + 3 = 121 := by decide
    rw [he] at h
    exact h
  refine ⟨120, ?_, 121, ⟨by decide, hodd⟩, by decide, ?_, fun hc => hc oneTwentyOne_composite⟩
  · intro n hd hB
    exact truncated_correct_on_bound hd.1 hd.2 hB
  · unfold truncated
    rw [ite_eq_right (by decide : ¬ (121 ≤ 120))]

/-- **咬到了**：这个截断判据不是自带上界的。`not_both` 第一次喂上带 `dom` 的真肉。 -/
theorem not_both_bites :
    ¬ SelfBoundedOn (fun n => 3 ≤ n ∧ IsOddSub n) (truncated 120)
      (fun n => ¬ IsCompositeSub n) :=
  not_both needsExternalBound_truncated

/-! ### 与 n/a-12 的关系（别混）

  这条是**骨架级**反例：它证明 `NeedsExternalBound` 能在非平凡 dom 上成立，
  所以 `not_both` 不是空转。
  它**不是** Reams 那条定理：人家的 `B` 是两个已发表数值验证的假设，
  不是"截断后默认答是"。真例仍标 **n/a-12**，不填零。
-/
/-! ## 补丁区 XIII：必要性侧（低于阈值一定说谎）与阈值的等号

  两块模拟引理：
  · `primeAux'_walk`：一路不停点，燃料烧光时返回值 = 燃料 0 那一支的读数；
  · `primeAux'_walk_to_stop`：路上第 s 步才到停点，那么任何 `fuel ≥ s` 都答 `true`。
  合起来：`primeAux' n fuel 3 = true ↔ forceSteps n ≤ fuel`——阈值是等号，不是单侧。
-/

/-- `3 + 2n` 这一格一定已越线（给 `stepsToStop_spec` 当护栏）。 -/
theorem three_plus_two_n_stops (n : Nat) : subCnt (3 + 2 * n) n < 3 + 2 * n := by
  have h1 : n < 3 + 2 * n := by omega
  have h2 : 3 + 2 * n ≤ (3 + 2 * n) * (3 + 2 * n) :=
    Nat.le_mul_of_pos_right (n := 3 + 2 * n) (by omega)
  exact (stopsAt_iff_sq (n := n) (d := 3 + 2 * n) (by omega)).mpr (by omega)

/-- **一路不停点**：燃料烧光时的返回值，就是燃料 0 那一支的读数。 -/
theorem primeAux'_walk (n : Nat) (hnc : ¬ IsCompositeSub n) :
    ∀ fuel d, 3 ≤ d → (∀ j, j < fuel → ¬ (subCnt (d + 2 * j) n < d + 2 * j)) →
      primeAux' n fuel d
        = (if subCnt (d + 2 * fuel) n < d + 2 * fuel then true else false) := by
  intro fuel
  induction fuel with
  | zero =>
      intro d hd h
      show (if subCnt d n < d then true else false)
        = (if subCnt (d + 2 * 0) n < d + 2 * 0 then true else false)
      rfl
  | succ fuel ih =>
      intro d hd h
      have hunf : primeAux' n (fuel + 1) d =
          (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
           else if subCnt d n < d then true
           else primeAux' n fuel (d + 2)) := by
        simp only [primeAux', subDivMod_eq, Prod.fst, Prod.snd]
      rw [hunf]
      have h0 : ¬ (subCnt d n < d) := h 0 (by omega)
      by_cases hf : rem d n = 0 ∧ 3 ≤ subCnt d n
      · rw [ite_eq_left hf]
        exact absurd ((compositeSub_mulFree n).mpr
          ⟨d, by omega, hf.2,
           by rw [modBySub_eq_rem (by omega : 0 < d)]; exact hf.1⟩) hnc
      · rw [ite_eq_right hf, ite_eq_right h0]
        have h' : ∀ j, j < fuel → ¬ (subCnt ((d + 2) + 2 * j) n < (d + 2) + 2 * j) := by
          intro j hj
          have hh := h (j + 1) (by omega)
          have heq : d + 2 * (j + 1) = (d + 2) + 2 * j := by omega
          rw [heq] at hh
          exact hh
        rw [ih (d + 2) (by omega) h']
        have heq2 : (d + 2) + 2 * fuel = d + 2 * (fuel + 1) := by omega
        rw [heq2]

/-- **第 s 步到停点**：任何 `fuel ≥ s` 都答 `true`（多出来的燃料不再被消费）。 -/
theorem primeAux'_walk_to_stop (n : Nat) (hnc : ¬ IsCompositeSub n) :
    ∀ fuel d s, 3 ≤ d → s ≤ fuel →
      (∀ j, j < s → ¬ (subCnt (d + 2 * j) n < d + 2 * j)) →
      subCnt (d + 2 * s) n < d + 2 * s →
      primeAux' n fuel d = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro d s hd hs h hstop
      have hs0 : s = 0 := by omega
      subst hs0
      show (if subCnt d n < d then true else false) = true
      rw [ite_eq_left (by simpa using hstop)]
  | succ fuel ih =>
      intro d s hd hs h hstop
      have hunf : primeAux' n (fuel + 1) d =
          (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
           else if subCnt d n < d then true
           else primeAux' n fuel (d + 2)) := by
        simp only [primeAux', subDivMod_eq, Prod.fst, Prod.snd]
      rw [hunf]
      rcases Nat.eq_zero_or_pos s with hs0 | hpos
      · subst hs0
        have hd_stop : subCnt d n < d := by simpa using hstop
        by_cases hf : rem d n = 0 ∧ 3 ≤ subCnt d n
        · rw [ite_eq_left hf]
          exact absurd ((compositeSub_mulFree n).mpr
            ⟨d, by omega, hf.2,
             by rw [modBySub_eq_rem (by omega : 0 < d)]; exact hf.1⟩) hnc
        · rw [ite_eq_right hf, ite_eq_left hd_stop]
      · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have h0 : ¬ (subCnt d n < d) := h 0 (by omega)
        by_cases hf : rem d n = 0 ∧ 3 ≤ subCnt d n
        · rw [ite_eq_left hf]
          exact absurd ((compositeSub_mulFree n).mpr
            ⟨d, by omega, hf.2,
             by rw [modBySub_eq_rem (by omega : 0 < d)]; exact hf.1⟩) hnc
        · rw [ite_eq_right hf, ite_eq_right h0]
          have h' : ∀ j, j < s' → ¬ (subCnt ((d + 2) + 2 * j) n < (d + 2) + 2 * j) := by
            intro j hj
            have hh := h (j + 1) (by omega)
            have heq : d + 2 * (j + 1) = (d + 2) + 2 * j := by omega
            rw [heq] at hh
            exact hh
          have hstop' : subCnt ((d + 2) + 2 * s') n < (d + 2) + 2 * s' := by
            have heq : d + 2 * (s' + 1) = (d + 2) + 2 * s' := by omega
            rw [heq] at hstop
            exact hstop
          exact ih (d + 2) s' (by omega) (by omega) h' hstop'

/-- **低于阈值一定答 `false`**：不复合的 n 在这里被说成"不是素数"，这是假阴性，是说谎。 -/
theorem primeAux'_lies_below_threshold {n : Nat} (hnc : ¬ IsCompositeSub n)
    {fuel : Nat} (hf : fuel < forceSteps n) : primeAux' n fuel 3 = false := by
  have hmin : ∀ j, j < fuel → ¬ (subCnt (3 + 2 * j) n < 3 + 2 * j) := by
    intro j hj
    have hlt : j < stepsToStop n n 3 := by unfold forceSteps at hf; omega
    exact stepsToStop_min n n 3 j hlt
  have hstop : ¬ (subCnt (3 + 2 * fuel) n < 3 + 2 * fuel) := by
    have hlt : fuel < stepsToStop n n 3 := by unfold forceSteps at hf; omega
    exact stepsToStop_min n n 3 fuel hlt
  rw [primeAux'_walk n hnc fuel 3 (by decide) hmin, ite_eq_right hstop]

/-- **达到阈值一定答 `true`**。 -/
theorem primeAux'_truth_above_threshold {n : Nat} (hnc : ¬ IsCompositeSub n)
    {fuel : Nat} (hf : forceSteps n ≤ fuel) : primeAux' n fuel 3 = true := by
  have hmin : ∀ j, j < forceSteps n → ¬ (subCnt (3 + 2 * j) n < 3 + 2 * j) := by
    intro j hj
    exact stepsToStop_min n n 3 j hj
  have hspec : subCnt (3 + 2 * stepsToStop n n 3) n < 3 + 2 * stepsToStop n n 3 :=
    stepsToStop_spec n n 3 (by simpa using three_plus_two_n_stops n)
  exact primeAux'_walk_to_stop n hnc fuel 3 (forceSteps n) (by decide) hf hmin hspec

/-- **阈值是等号**：`primeAux' n fuel 3 = true` 恰好当燃料够走完整条路。
    这是 `isPrimeSub'_tight` 与 `primeAux'_lies_below_threshold` 的合并，
    也是"界 = 计算路径长度"的最终形态。 -/
theorem threshold_exact {n : Nat} (hnc : ¬ IsCompositeSub n) (fuel : Nat) :
    primeAux' n fuel 3 = true ↔ forceSteps n ≤ fuel := by
  constructor
  · intro ht
    rcases Nat.lt_or_ge fuel (forceSteps n) with hlt | hge
    · have hl := primeAux'_lies_below_threshold hnc hlt
      rw [ht] at hl
      exact absurd hl (by decide)
    · exact hge
  · intro hge
    exact primeAux'_truth_above_threshold hnc hge
/-! ## 补丁区 XIV：无 fuel 判据（终止性交给内核的度量，不靠外部传参）

  `primeAux'` 签名里有 `fuel`；这里把它删掉：`primeNF n d` 只用 `d` 递归，
  终止性由 `termination_by n + 1 - d` 交给内核。度量之所以递减，
  靠的是"继续"那一支必然 `d ≤ subCnt d n`，而 `subCnt d n * d ≤ n`。
-/

def primeNF (n : Nat) : Nat → Bool
  | d =>
      if rem d n = 0 ∧ 3 ≤ subCnt d n then false
      else if subCnt d n < d then true
      else primeNF n (d + 2)
termination_by d => n + 1 - d
decreasing_by
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0
    omega
  · have h1 : d ≤ subCnt d n := by omega
    have h2 : d * d ≤ subCnt d n * d := Nat.mul_le_mul_right d h1
    have h3 : subCnt d n * d ≤ n := subCnt_mul_le hdpos n
    have h4 : d ≤ d * d := by
      have hh := Nat.mul_le_mul_left d (show 1 ≤ d by omega)
      simpa using hh
    have h5 : d ≤ n := Nat.le_trans h4 (Nat.le_trans h2 h3)
    omega

/-- 顶层判据：类型是 `Nat → Bool`，**没有** fuel 参数。 -/
def isPrimeNF (n : Nat) : Bool := primeNF n 3

theorem primeNF_unfold (n d : Nat) :
    primeNF n d =
      (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
       else if subCnt d n < d then true
       else primeNF n (d + 2)) := by
  rw [primeNF.eq_1]

/-- 不变量平移：已测过 `3..d-2`，且 `d` 不是因子 ⟹ 已测过 `3..d`。
    （`d+1` 是偶数，奇数不可能被偶数整除。） -/
theorem hinv_shift {n d : Nat} (hodd : n % 2 = 1) (hpd : d % 2 = 1)
    (hinv : ∀ e, 3 ≤ e → e < d → ¬ (rem e n = 0 ∧ 3 ≤ subCnt e n))
    (h1 : ¬ (rem d n = 0 ∧ 3 ≤ subCnt d n)) :
    ∀ e, 3 ≤ e → e < d + 2 → ¬ (rem e n = 0 ∧ 3 ≤ subCnt e n) := by
  intro e he3 helt
  rcases Nat.lt_or_ge e d with hlt | hge
  · exact hinv e he3 hlt
  · by_cases hed : e = d
    · subst hed; exact h1
    · have hee : e = d + 1 := by omega
      subst hee
      rintro ⟨hr, _⟩
      have hdvd : d + 1 ∣ n := by
        refine ⟨subCnt (d + 1) n, ?_⟩
        have hs : n = subCnt (d + 1) n * (d + 1) + rem (d + 1) n :=
          (subCnt_spec (m := d + 1) (r := n) (by omega)).1
        calc n = subCnt (d + 1) n * (d + 1) + rem (d + 1) n := hs
          _ = subCnt (d + 1) n * (d + 1) := by rw [hr, Nat.add_zero]
          _ = (d + 1) * subCnt (d + 1) n := Nat.mul_comm _ _
      obtain ⟨c, hc'⟩ := hdvd
      have hoddn : ((d + 1) * c) % 2 = 1 := by rw [← hc']; exact hodd
      have hd1 : (d + 1) % 2 = 0 := by
        have h := Nat.add_mod d 1 2
        rw [hpd] at h
        rw [h]
      have hm := Nat.mul_mod (d + 1) c 2
      rw [hoddn, hd1] at hm
      simp at hm

/-- 答 `false` 只可能来自抓到因子，因此一定是合数（不需要奇性）。 -/
theorem primeNF_false_imp_composite (n : Nat) :
    ∀ m d, n + 1 - d ≤ m → 3 ≤ d → primeNF n d = false → IsCompositeSub n := by
  intro m
  induction m with
  | zero =>
      intro d hm hd h
      have hnd : n < d := by omega
      rw [primeNF_unfold] at h
      have h0 : subCnt d n = 0 := subCnt_zero_of_lt hnd
      rw [h0] at h
      rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h
      exact absurd h (by decide)
  | succ m ih =>
      intro d hm hd h
      rw [primeNF_unfold] at h
      by_cases hf : rem d n = 0 ∧ 3 ≤ subCnt d n
      · rw [ite_eq_left hf] at h
        exact (compositeSub_mulFree n).mpr ⟨d, by omega, hf.2,
          by rw [modBySub_eq_rem (by omega : 0 < d)]; exact hf.1⟩
      · rw [ite_eq_right hf] at h
        by_cases hs : subCnt d n < d
        · rw [ite_eq_left hs] at h
          exact absurd h (by decide)
        · rw [ite_eq_right hs] at h
          exact ih (d + 2) (by omega) (by omega) h

/-- 正向（健全）：答 `true` 且没漏测任何更小的候选 ⟹ 不是合数。 -/
theorem primeNF_forward (n : Nat) (hodd : n % 2 = 1) :
    ∀ m d, n + 1 - d ≤ m → 3 ≤ d → d % 2 = 1 →
      (∀ e, 3 ≤ e → e < d → ¬ (rem e n = 0 ∧ 3 ≤ subCnt e n)) →
      primeNF n d = true → ¬ IsCompositeSub n := by
  intro m
  induction m with
  | zero =>
      intro d hm hd hpd hinv h hc
      have hnd : n < d := by omega
      obtain ⟨a, b, ha3, hb3, hab, hn⟩ := composite_odd_factor hodd hc
      have haa : a * a ≤ n := by rw [hn]; exact Nat.mul_le_mul_left a hab
      have ha1 : a ≤ a * a := by
        have hh := Nat.mul_le_mul_left a (show 1 ≤ a by omega)
        simpa using hh
      have halt : a < d := Nat.lt_of_le_of_lt (Nat.le_trans ha1 haa) hnd
      exact hinv a ha3 halt ⟨dvd_imp_rem_zero ⟨b, hn⟩, by
        rw [hn, Nat.mul_comm a b, subCnt_mul (by omega)]
        exact hb3⟩
  | succ m ih =>
      intro d hm hd hpd hinv h hc
      rw [primeNF_unfold] at h
      by_cases hf : rem d n = 0 ∧ 3 ≤ subCnt d n
      · rw [ite_eq_left hf] at h
        exact absurd h (by decide)
      · rw [ite_eq_right hf] at h
        by_cases hs : subCnt d n < d
        · rw [ite_eq_left hs] at h
          obtain ⟨a, b, ha3, hb3, hab, hn⟩ := composite_odd_factor hodd hc
          have haa : a * a ≤ n := by rw [hn]; exact Nat.mul_le_mul_left a hab
          have hna : n < d * d := by
            rcases Nat.lt_or_ge n (d * d) with h1 | h1
            · exact h1
            · exact absurd ((sq_stop_iff (d := d) (N := n) (by omega)).mp h1)
                (Nat.not_le.mpr hs)
          have halt : a < d := lt_of_sq_lt_sq (Nat.lt_of_le_of_lt haa hna)
          exact hinv a ha3 halt ⟨dvd_imp_rem_zero ⟨b, hn⟩, by
            rw [hn, Nat.mul_comm a b, subCnt_mul (by omega)]
            exact hb3⟩
        · rw [ite_eq_right hs] at h
          exact ih (d + 2) (by omega) (by omega) (odd_add_two hpd)
            (hinv_shift hodd hpd hinv hf) h hc

/-- 反向（完备）：不是合数 ⟹ 一定答 `true`（因子分支根本进不去）。 -/
theorem primeNF_backward (n : Nat) (hodd : n % 2 = 1) (hnc : ¬ IsCompositeSub n) :
    ∀ m d, n + 1 - d ≤ m → 3 ≤ d → d % 2 = 1 →
      (∀ e, 3 ≤ e → e < d → ¬ (rem e n = 0 ∧ 3 ≤ subCnt e n)) →
      primeNF n d = true := by
  intro m
  induction m with
  | zero =>
      intro d hm hd hpd hinv
      have hnd : n < d := by omega
      rw [primeNF_unfold]
      rw [ite_eq_right (by
        rintro ⟨hr, hk⟩
        exact hnc ((compositeSub_mulFree n).mpr ⟨d, by omega, hk,
          by rw [modBySub_eq_rem (by omega : 0 < d)]; exact hr⟩))]
      have h0 : subCnt d n = 0 := subCnt_zero_of_lt hnd
      rw [ite_eq_left (by rw [h0]; omega)]
  | succ m ih =>
      intro d hm hd hpd hinv
      rw [primeNF_unfold]
      have hnf : ¬ (rem d n = 0 ∧ 3 ≤ subCnt d n) := by
        rintro ⟨hr, hk⟩
        exact hnc ((compositeSub_mulFree n).mpr ⟨d, by omega, hk,
          by rw [modBySub_eq_rem (by omega : 0 < d)]; exact hr⟩)
      rw [ite_eq_right hnf]
      by_cases hs : subCnt d n < d
      · rw [ite_eq_left hs]
      · rw [ite_eq_right hs]
        exact ih (d + 2) (by omega) (by omega) (odd_add_two hpd)
          (hinv_shift hodd hpd hinv hnf)

/-- **无 fuel 判据的等价定理**。 -/
theorem isPrimeNF_correct {n : Nat} (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    isPrimeNF n = true ↔ ¬ IsCompositeSub n := by
  constructor
  · intro h
    exact primeNF_forward n hodd (n + 1 - 3) 3 (by omega) (by decide) (by decide)
      (by intro e he3 helt; omega) h
  · intro hnc
    exact primeNF_backward n hodd hnc (n + 1 - 3) 3 (by omega) (by decide) (by decide)
      (by intro e he3 helt; omega)

theorem isPrimeNF_correct_sub {n : Nat} (hn3 : 3 ≤ n) (ho : IsOddSub n) :
    isPrimeNF n = true ↔ ¬ IsCompositeSub n :=
  isPrimeNF_correct hn3 (isOddSub_imp ho)

/-- 具体求值：无 fuel 判据在 9 上一脚踩到 3 这个因子，答 `false`。 -/
theorem isPrimeNF_nine : isPrimeNF 9 = false := by
  rw [isPrimeNF, primeNF_unfold]
  have hr : rem 3 9 = 0 := dvd_imp_rem_zero ⟨3, by decide⟩
  have hk : subCnt 3 9 = 3 := by
    have h := subCnt_mul (m := 3) (by decide : 0 < 3) 3
    simpa using h
  rw [hr, hk]
  simp

/-- **类型事实**：存在一个签名里没有 fuel 的判据，在域内与"非合数"等价。
    这一条之前只能是注释，现在是定理。 -/
theorem exists_fuelless_decider :
    ∃ D : Nat → Bool, ∀ n, 3 ≤ n → IsOddSub n → (D n = true ↔ ¬ IsCompositeSub n) :=
  ⟨isPrimeNF, fun n h3 ho => isPrimeNF_correct_sub h3 ho⟩


/-! ## 补丁区 XV：焊接 `primeNF n 3` 与 `primeAux' n (forceSteps n) 3`

  关键不是"两步数相等"——**它们不是同一个函数**（`pathSteps_ne_stepsToStop`：
  `stepsToStop` 只盯停点，`pathSteps` 盯"停点或因子"，抓到因子时后者归零）。
  焊接真正要证的是"富燃料无害"：primeAux' 手里的燃料只要不少于决策步数，
  答案就定死，多出来的燃料不再被消费。
  所有归纳都加 `d ≤ n`——奇性 `hodd` 与 `d % 2 = 1` 不是装饰，
  `no_factor_at_stop` 要靠它们把"停点上不会有因子"这一步咬合。
-/

/-- 决策步数：从 `d` 走到"因子或停点"需要几步（与 `primeNF` 逐字同构）。 -/
def pathSteps (n : Nat) : Nat → Nat
  | d =>
      if rem d n = 0 ∧ 3 ≤ subCnt d n then 0
      else if subCnt d n < d then 0
      else 1 + pathSteps n (d + 2)
termination_by d => n + 1 - d
decreasing_by
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0
    omega
  · have h1 : d ≤ subCnt d n := by omega
    have h2 : d * d ≤ subCnt d n * d := Nat.mul_le_mul_right d h1
    have h3 : subCnt d n * d ≤ n := subCnt_mul_le hdpos n
    have h4 : d ≤ d * d := by
      have hh := Nat.mul_le_mul_left d (show 1 ≤ d by omega)
      simpa using hh
    have h5 : d ≤ n := Nat.le_trans h4 (Nat.le_trans h2 h3)
    omega

theorem pathSteps_unfold (n d : Nat) :
    pathSteps n d =
      (if rem d n = 0 ∧ 3 ≤ subCnt d n then 0
       else if subCnt d n < d then 0
       else 1 + pathSteps n (d + 2)) := by
  rw [pathSteps.eq_1]

/-- primeAux' 走一步（既没因子也没到停点）。 -/
theorem primeAux'_step {n d f : Nat}
    (hf : ¬ (rem d n = 0 ∧ 3 ≤ subCnt d n)) (hs : ¬ (subCnt d n < d)) :
    primeAux' n (f + 1) d = primeAux' n f (d + 2) := by
  have hunf : primeAux' n (f + 1) d =
      (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
       else if subCnt d n < d then true
       else primeAux' n f (d + 2)) := by
    simp only [primeAux', subDivMod_eq]
  rw [hunf, ite_eq_right hf, ite_eq_right hs]

/-- 已达停点、且本点不是因子 ⟹ 任意燃料都答 `true`（不需要 `¬IsCompositeSub`）。 -/
theorem primeAux'_at_stop' {n d : Nat}
    (hnf : ¬ (rem d n = 0 ∧ 3 ≤ subCnt d n)) (hs : subCnt d n < d) :
    ∀ fuel, primeAux' n fuel d = true := by
  intro fuel
  induction fuel with
  | zero =>
      show (if subCnt d n < d then true else false) = true
      rw [ite_eq_left hs]
  | succ f ih =>
      have hunf : primeAux' n (f + 1) d =
          (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
           else if subCnt d n < d then true
           else primeAux' n f (d + 2)) := by
        simp only [primeAux', subDivMod_eq]
      rw [hunf, ite_eq_right hnf, ite_eq_left hs]

/-- **停点上不会有因子**（奇性在这里咬合）：若 `d` 同时是停点又是因子，
    则 `k = subCnt d n` 是更小的奇因子，与"3..d−2 都没因子"矛盾。 -/
theorem no_factor_at_stop {n d : Nat} (hodd : n % 2 = 1) (hd : 3 ≤ d)
    (hinv : ∀ e, 3 ≤ e → e < d → ¬ (rem e n = 0 ∧ 3 ≤ subCnt e n))
    (hs : subCnt d n < d) :
    ¬ (rem d n = 0 ∧ 3 ≤ subCnt d n) := by
  rintro ⟨hr, hk⟩
  have hspec := subCnt_spec (m := d) (r := n) (by omega : 0 < d)
  have hk' : n = subCnt d n * d := by
    have h1 : n = subCnt d n * d + rem d n := hspec.1
    rw [hr, Nat.add_zero] at h1
    exact h1
  have hdm : n < d * d := by
    rcases Nat.lt_or_ge n (d * d) with h | h
    · exact h
    · exact absurd ((sq_stop_iff (d := d) (N := n) (by omega)).mp h) (Nat.not_le.mpr hs)
  have hkd : subCnt d n < d := by
    rcases Nat.lt_or_ge (subCnt d n) d with h | h
    · exact h
    · have h1 : d * d ≤ subCnt d n * d := Nat.mul_le_mul_right d h
      rw [← hk'] at h1
      exact absurd h1 (Nat.not_le.mpr hdm)
  have hrem : rem (subCnt d n) n = 0 := dvd_imp_rem_zero ⟨d, hk'⟩
  have hn2 : d * subCnt d n = n := by rw [Nat.mul_comm]; exact hk'.symm
  have hcnt : 3 ≤ subCnt (subCnt d n) n := by
    have hm : 0 < subCnt d n := by omega
    have h1 : subCnt (subCnt d n) (d * subCnt d n) = d := subCnt_mul hm d
    rw [hn2] at h1
    rw [h1]
    exact hd
  exact hinv (subCnt d n) hk hkd ⟨hrem, hcnt⟩

/-- **两条步数不是同一个函数**：在"是因子但还没到停点"的状态上，
    `pathSteps` 归零（决策点），`stepsToStop` 却继续往前走。 -/
theorem pathSteps_ne_stepsToStop {n d b : Nat}
    (hf : rem d n = 0 ∧ 3 ≤ subCnt d n) (hs : ¬ (subCnt d n < d)) :
    pathSteps n d = 0 ∧ stepsToStop n (b + 1) d = 1 + stepsToStop n b (d + 2) := by
  constructor
  · rw [pathSteps_unfold, ite_eq_left hf]
  · have hunf : stepsToStop n (b + 1) d =
        (if subCnt d n < d then 0 else 1 + stepsToStop n b (d + 2)) := rfl
    rw [hunf, ite_eq_right hs]

/-- 非停点状态必有 `d ≤ n`（`d·d ≤ n` 的直接推论）。 -/
theorem le_of_not_stop {n d : Nat} (hd : 3 ≤ d) (hs : ¬ (subCnt d n < d)) :
    d * d ≤ n := by
  have h1 : d ≤ subCnt d n := Nat.le_of_not_lt hs
  have h2 : d * d ≤ subCnt d n * d := Nat.mul_le_mul_right d h1
  have h3 : subCnt d n * d ≤ n := subCnt_mul_le (by omega) n
  exact Nat.le_trans h2 h3

/-- 继续走一步时 `d` 离 `n` 至少还有 2 格。 -/
theorem succ_le_of_not_stop {n d : Nat} (hd : 3 ≤ d) (hs : ¬ (subCnt d n < d)) :
    d + 2 ≤ n := by
  have h1 : d * d ≤ n := le_of_not_stop hd hs
  have h2 : 3 * 3 ≤ d * d := Nat.mul_le_mul hd hd
  have h3 : d + 2 ≤ 3 * d := by omega
  have h4 : 3 * d ≤ d * d := by
    rw [Nat.mul_comm 3 d]
    exact Nat.mul_le_mul_left d hd
  omega

/-- 归纳度量的传递：`d` 前进一步，度量至少减一。 -/
theorem measure_step {n d m : Nat} (hd : 3 ≤ d) (hdn : d ≤ n)
    (hm : n + 1 - d ≤ m + 1) : n + 1 - (d + 2) ≤ m := by omega

/-- **主桥**：`primeNF` 与"燃料 = 决策步数"的 `primeAux'` 逐位相同。 -/
theorem primeNF_eq_at_pathSteps (n : Nat) (hodd : n % 2 = 1) :
    ∀ m d, n + 1 - d ≤ m → 3 ≤ d → d ≤ n → d % 2 = 1 →
      (∀ e, 3 ≤ e → e < d → ¬ (rem e n = 0 ∧ 3 ≤ subCnt e n)) →
      primeNF n d = primeAux' n (pathSteps n d) d := by
  intro m
  induction m with
  | zero =>
      intro d hm hd hdn hpd hinv
      have hnd : n < d := by omega
      have h0 : subCnt d n = 0 := subCnt_zero_of_lt hnd
      have hst : subCnt d n < d := by rw [h0]; omega
      have hnf : ¬ (rem d n = 0 ∧ 3 ≤ subCnt d n) := by rw [h0]; omega
      have hp0 : pathSteps n d = 0 := by
        rw [pathSteps_unfold, ite_eq_right hnf, ite_eq_left hst]
      rw [primeNF_unfold, hp0, ite_eq_right hnf, ite_eq_left hst]
      show true = (if subCnt d n < d then true else false)
      rw [ite_eq_left hst]
  | succ m ih =>
      intro d hm hd hdn hpd hinv
      by_cases hf : rem d n = 0 ∧ 3 ≤ subCnt d n
      · have hp0 : pathSteps n d = 0 := by rw [pathSteps_unfold, ite_eq_left hf]
        rw [primeNF_unfold, hp0, ite_eq_left hf]
        show false = (if subCnt d n < d then true else false)
        rw [ite_eq_right (fun hs => no_factor_at_stop hodd hd hinv hs hf)]
      · have hp : pathSteps n d = (if subCnt d n < d then 0 else 1 + pathSteps n (d + 2)) := by
          rw [pathSteps_unfold, ite_eq_right hf]
        rw [primeNF_unfold, hp, ite_eq_right hf]
        by_cases hs : subCnt d n < d
        · rw [ite_eq_left hs, ite_eq_left hs]
          show true = (if subCnt d n < d then true else false)
          rw [ite_eq_left hs]
        · rw [ite_eq_right hs, ite_eq_right hs]
          have hstep : primeAux' n (1 + pathSteps n (d + 2)) d
              = primeAux' n (pathSteps n (d + 2)) (d + 2) := by
            have hone : 1 + pathSteps n (d + 2) = pathSteps n (d + 2) + 1 := by omega
            rw [hone]
            exact primeAux'_step hf hs
          rw [hstep]
          have hd2n : d + 2 ≤ n := succ_le_of_not_stop hd hs
          exact ih (d + 2) (measure_step hd hdn hm) (by omega) hd2n (odd_add_two hpd)
            (hinv_shift hodd hpd hinv hf)

/-- **富燃料无害**：燃料只要不少于决策步数，多给不改变答案。 -/
theorem primeAux'_extra_fuel (n : Nat) (hodd : n % 2 = 1) :
    ∀ m d fuel, n + 1 - d ≤ m → 3 ≤ d → d ≤ n → d % 2 = 1 →
      (∀ e, 3 ≤ e → e < d → ¬ (rem e n = 0 ∧ 3 ≤ subCnt e n)) →
      pathSteps n d ≤ fuel → primeAux' n fuel d = primeAux' n (pathSteps n d) d := by
  intro m
  induction m with
  | zero =>
      intro d fuel hm hd hdn hpd hinv hle
      have hnd : n < d := by omega
      have h0 : subCnt d n = 0 := subCnt_zero_of_lt hnd
      have hst : subCnt d n < d := by rw [h0]; omega
      have hnf : ¬ (rem d n = 0 ∧ 3 ≤ subCnt d n) := by rw [h0]; omega
      have hp0 : pathSteps n d = 0 := by
        rw [pathSteps_unfold, ite_eq_right hnf, ite_eq_left hst]
      rw [hp0]
      exact (primeAux'_at_stop' hnf hst fuel).trans
        (primeAux'_at_stop' hnf hst 0).symm
  | succ m ih =>
      intro d fuel hm hd hdn hpd hinv hle
      by_cases hf : rem d n = 0 ∧ 3 ≤ subCnt d n
      · have hp0 : pathSteps n d = 0 := by rw [pathSteps_unfold, ite_eq_left hf]
        have hns : ¬ (subCnt d n < d) := fun hs => no_factor_at_stop hodd hd hinv hs hf
        rw [hp0]
        show primeAux' n fuel d = primeAux' n 0 d
        rcases fuel with _ | f
        · rfl
        · have hunf : primeAux' n (f + 1) d =
              (if rem d n = 0 ∧ 3 ≤ subCnt d n then false
               else if subCnt d n < d then true
               else primeAux' n f (d + 2)) := by
            simp only [primeAux', subDivMod_eq]
          rw [hunf, ite_eq_left hf]
          show false = (if subCnt d n < d then true else false)
          rw [ite_eq_right hns]
      · by_cases hs : subCnt d n < d
        · have hp0 : pathSteps n d = 0 := by
            rw [pathSteps_unfold, ite_eq_right hf, ite_eq_left hs]
          rw [hp0]
          exact (primeAux'_at_stop' hf hs fuel).trans
            (primeAux'_at_stop' hf hs 0).symm
        · have hps : pathSteps n d = 1 + pathSteps n (d + 2) := by
            rw [pathSteps_unfold, ite_eq_right hf, ite_eq_right hs]
          rw [hps]
          rcases fuel with _ | f
          · omega
          · have hstep1 : primeAux' n (f + 1) d = primeAux' n f (d + 2) :=
              primeAux'_step hf hs
            have hstep2 : primeAux' n (1 + pathSteps n (d + 2)) d
                = primeAux' n (pathSteps n (d + 2)) (d + 2) := by
              have hone : 1 + pathSteps n (d + 2) = pathSteps n (d + 2) + 1 := by omega
              rw [hone]
              exact primeAux'_step hf hs
            rw [hstep1, hstep2]
            have hle' : pathSteps n (d + 2) ≤ f := by omega
            have hd2n : d + 2 ≤ n := succ_le_of_not_stop hd hs
            exact ih (d + 2) f (measure_step hd hdn hm) (by omega) hd2n (odd_add_two hpd)
              (hinv_shift hodd hpd hinv hf) hle'

/-- `pathSteps` 不超过 `stepsToStop`：决策点不会晚于停点。 -/
theorem pathSteps_le_stepsToStop (n : Nat) :
    ∀ m d b, n + 1 - d ≤ m → 3 ≤ d → d ≤ n → pathSteps n d ≤ b →
      pathSteps n d ≤ stepsToStop n b d := by
  intro m
  induction m with
  | zero =>
      intro d b hm hd hdn h
      have hnd : n < d := by omega
      have h0 : subCnt d n = 0 := subCnt_zero_of_lt hnd
      have hst : subCnt d n < d := by rw [h0]; omega
      have hnf : ¬ (rem d n = 0 ∧ 3 ≤ subCnt d n) := by rw [h0]; omega
      have hp0 : pathSteps n d = 0 := by
        rw [pathSteps_unfold, ite_eq_right hnf, ite_eq_left hst]
      rw [hp0]
      exact Nat.zero_le _
  | succ m ih =>
      intro d b hm hd hdn h
      have hp : pathSteps n d =
          (if rem d n = 0 ∧ 3 ≤ subCnt d n then 0
           else if subCnt d n < d then 0
           else 1 + pathSteps n (d + 2)) := pathSteps_unfold n d
      rw [hp] at h ⊢
      by_cases hf : rem d n = 0 ∧ 3 ≤ subCnt d n
      · rw [ite_eq_left hf] at h ⊢
        exact Nat.zero_le _
      · rw [ite_eq_right hf] at h ⊢
        by_cases hs : subCnt d n < d
        · rw [ite_eq_left hs] at h ⊢
          exact Nat.zero_le _
        · rw [ite_eq_right hs] at h ⊢
          rcases b with _ | b'
          · omega
          · have hunf : stepsToStop n (b' + 1) d =
                (if subCnt d n < d then 0 else 1 + stepsToStop n b' (d + 2)) := rfl
            rw [hunf, ite_eq_right hs]
            have hle' : pathSteps n (d + 2) ≤ b' := by
              have h' : pathSteps n (d + 2) + 1 ≤ b' + 1 := by omega
              exact Nat.le_of_succ_le_succ h'
            have hd2n : d + 2 ≤ n := succ_le_of_not_stop hd hs
            have hrec := ih (d + 2) b' (measure_step hd hdn hm) (by omega) hd2n hle'
            exact Nat.add_le_add_left hrec 1

/-- `pathSteps` 的粗上界：每步 `d` 前进 2，所以步数不超过 `n − d`。 -/
theorem pathSteps_le_gap (n : Nat) :
    ∀ m d, n + 1 - d ≤ m → 3 ≤ d → d ≤ n → pathSteps n d ≤ n - d := by
  intro m
  induction m with
  | zero =>
      intro d hm hd hdn
      have hnd : n < d := by omega
      have h0 : subCnt d n = 0 := subCnt_zero_of_lt hnd
      have hst : subCnt d n < d := by rw [h0]; omega
      have hnf : ¬ (rem d n = 0 ∧ 3 ≤ subCnt d n) := by rw [h0]; omega
      have hp0 : pathSteps n d = 0 := by
        rw [pathSteps_unfold, ite_eq_right hnf, ite_eq_left hst]
      rw [hp0]
      omega
  | succ m ih =>
      intro d hm hd hdn
      have hp : pathSteps n d =
          (if rem d n = 0 ∧ 3 ≤ subCnt d n then 0
           else if subCnt d n < d then 0
           else 1 + pathSteps n (d + 2)) := pathSteps_unfold n d
      rw [hp]
      by_cases hf : rem d n = 0 ∧ 3 ≤ subCnt d n
      · rw [ite_eq_left hf]
        omega
      · rw [ite_eq_right hf]
        by_cases hs : subCnt d n < d
        · rw [ite_eq_left hs]
          omega
        · rw [ite_eq_right hs]
          have hrec := ih (d + 2) (measure_step hd hdn hm) (by omega)
            (succ_le_of_not_stop hd hs)
          have hsub : n - d = (n - (d + 2)) + 2 := by
            have h := succ_le_of_not_stop hd hs
            omega
          rw [hsub]
          omega

/-- **焊上了**：无 fuel 判据在 3 上的读数，等于"燃料 = 路径长度"的 primeAux'。 -/
theorem primeNF_n_3_eq {n : Nat} (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    primeNF n 3 = primeAux' n (forceSteps n) 3 := by
  have hinv : ∀ e, 3 ≤ e → e < 3 → ¬ (rem e n = 0 ∧ 3 ≤ subCnt e n) := by
    intro e he3 helt; omega
  have h1 : primeNF n 3 = primeAux' n (pathSteps n 3) 3 :=
    primeNF_eq_at_pathSteps n hodd (n + 1 - 3) 3 (by omega) (by decide) (by omega)
      (by decide) hinv
  have hgap : pathSteps n 3 ≤ n - 3 :=
    pathSteps_le_gap n (n + 1 - 3) 3 (by omega) (by decide) (by omega)
  have hb : pathSteps n 3 ≤ forceSteps n := by
    unfold forceSteps
    exact pathSteps_le_stepsToStop n (n + 1 - 3) 3 n (by omega) (by decide) (by omega)
      (by omega)
  have h2 : primeAux' n (forceSteps n) 3 = primeAux' n (pathSteps n 3) 3 :=
    primeAux'_extra_fuel n hodd (n + 1 - 3) 3 (forceSteps n) (by omega) (by decide)
      (by omega) (by decide) hinv hb
  rw [h1, h2]

#print axioms O14.pathSteps
#print axioms O14.no_factor_at_stop
#print axioms O14.pathSteps_ne_stepsToStop
#print axioms O14.primeNF_eq_at_pathSteps
#print axioms O14.primeAux'_extra_fuel
#print axioms O14.pathSteps_le_stepsToStop
#print axioms O14.pathSteps_le_gap
/-! ## 补丁区 XVI：公理探针（"公理必须可解释"的机器回答）

  三条公理 `propext / Classical.choice / Quot.sound` 不是"大家都认所以默认"，
  它们是**四条工具**的账单。下面四条定义/定理是本文件内可复现的对照实验：

  · 结构递归                      → 零公理
  · 良基递归 + `decreasing_by omega`  → 三条
  · 良基递归 + 核心引理证递减        → 零公理
  · `Nat.strongRecOn`             → Classical.choice（并标 noncomputable）

  也就是说：公理不是函数的属性，是**终止性证明写法**的属性。
-/

/-- 对照一：结构递归。 -/
def axStruct : Nat → Nat
  | 0 => 0
  | n + 1 => axStruct n

/-- 对照二：良基递归，递减由核心引理给出（不用 `omega`）。 -/
def axWF (n : Nat) : Nat :=
  if n = 0 then 0 else axWF (n - 1)
termination_by n
decreasing_by
  exact Nat.sub_lt (Nat.pos_of_ne_zero (by assumption)) (by decide)

/-- 对照三：良基递归，递减交给 `omega`。 -/
def axWFOmega (n : Nat) : Nat :=
  if n = 0 then 0 else axWFOmega (n - 1)
termination_by n
decreasing_by omega

/-- 对照四：命题层面的 `omega`。 -/
theorem axOmega (x y : Nat) (h : x < y) : x ≤ y := by omega

/-- 对照五：命题层面的核心引理。 -/
theorem axCore (x y : Nat) (h : x < y) : x ≤ y := Nat.le_of_lt h

#print axioms O14.axStruct
#print axioms O14.axWF
#print axioms O14.axWFOmega
#print axioms O14.axOmega
#print axioms O14.axCore

/-! ## 补丁区 XVII：无 fuel 的价目表（同一条方程，两种递归风格）

  上一轮曾判 `primeNF` / `pathSteps` 可通过"改写证明"清成零公理。**机器否了这条路。**
  下面是同一条方程、同一条"停"定理的两种写法：

  · 良基递归（`termination_by`，即"删掉 fuel"的写法）：展开要走 `WellFounded.fix`，
    方程引理 `eq_1` / `eq_def` 本身带 `Quot.sound`（可达性证明的 proof irrelevance 走商类型）。
  · 结构递归（`Nat.rec`，燃料写在括号里）：展开一层 `Nat.rec`，零公理。

  所以：**fuel 不是被删掉了，是被搬进了内核的良基机器里；那台机器的租子用 `Quot.sound` 付。**
-/

/-- 良基递归版：与 `subCnt` 同构，签名里没有 fuel。 -/
def axWFcnt (m : Nat) : Nat → Nat
  | r => if h : 0 < m ∧ m ≤ r then 1 + axWFcnt m (r - m) else 0
termination_by r => r
decreasing_by
  exact Nat.sub_lt (Nat.lt_of_lt_of_le h.1 h.2) h.1

/-- 结构递归版：同一批方程，燃料在括号里。 -/
def axStcnt (m : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, r => if h : 0 < m ∧ m ≤ r then 1 + axStcnt m fuel (r - m) else 0

/-- 同一条"停"定理，良基版：必须展开 `WellFounded.fix`。 -/
theorem axWFcnt_stop {m r : Nat} (h : ¬(0 < m ∧ m ≤ r)) : axWFcnt m r = 0 := by
  rw [axWFcnt]
  exact dite_eq_right h

/-- 同一条"停"定理，结构版：只展开一层 `Nat.rec`。 -/
theorem axStcnt_stop {m r fuel : Nat} (h : ¬(0 < m ∧ m ≤ r)) :
    axStcnt m (fuel + 1) r = 0 := by
  rw [axStcnt]
  exact dite_eq_right h

#print axioms O14.axWFcnt.eq_def
#print axioms O14.axWFcnt_stop
#print axioms O14.axStcnt_stop
#print axioms O14.modBySub_stop

#print axioms O14.primeNF_n_3_eq

/-! ## 补丁区 XVIII：`subCnt` 的零公理载体（结构递归 + 内部燃料）

  目的：证明"减法计数"的计算内容本身不需要 `Quot.sound`。
  `subCnt` 是良基递归，展开要付 `Quot.sound`（补丁区 XVII 已量）；这里给出**同一个函数**的
  结构递归载体 `subCntS`：签名相同（`Nat → Nat → Nat`，不新增参数），燃料取入口的 `r`，
  展开只走 `Nat.rec`，因此零公理、可 `#eval`，且与 `subCnt` 逐点相等（本节末定理）。
-/

/-- 结构递归的减法计数：燃料写在括号里，`fuel` 步之内若还能减就减。 -/
def scF (m : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, r => if h : 0 < m ∧ m ≤ r then 1 + scF m fuel (r - m) else 0

/-- 零公理载体：燃料 = 入口的 `r`（每步 `r` 至少减 1，故 `r` 步必够）。 -/
def subCntS (m r : Nat) : Nat := scF m r r

theorem scF_step {m r fuel : Nat} (h1 : 0 < m) (h2 : m ≤ r) :
    scF m (fuel + 1) r = 1 + scF m fuel (r - m) := by
  rw [scF]
  exact dite_eq_left ⟨h1, h2⟩

theorem scF_stop {m r fuel : Nat} (h : ¬(0 < m ∧ m ≤ r)) : scF m (fuel + 1) r = 0 := by
  rw [scF]
  exact dite_eq_right h

/-- **载体与良基版逐点相等**：燃料够（`r ≤ f`）时，结构版就是良基版。 -/
theorem scF_eq_subCnt {m : Nat} (hm : 0 < m) :
    ∀ r f, r ≤ f → scF m f r = subCnt m r := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro f hf
    by_cases hr : m ≤ r
    · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := by
        exact ⟨f - 1, by omega⟩
      rw [scF_step hm hr, subCnt_step hm hr]
      have hlt : r - m < r := Nat.sub_lt (Nat.lt_of_lt_of_le hm hr) hm
      rw [ih (r - m) hlt f' (by omega)]
    · by_cases hf0 : f = 0
      · subst hf0
        have hr0 : r = 0 := by omega
        subst hr0
        exact (subCnt_zero_of_lt hm).symm
      · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rw [scF_stop (by omega), subCnt_zero_of_lt (by omega)]

/-- 主定理：`subCntS` 与 `subCnt` 是同一个函数。 -/
theorem subCntS_eq_subCnt {m : Nat} (hm : 0 < m) (r : Nat) : subCntS m r = subCnt m r :=
  scF_eq_subCnt hm r r (Nat.le_refl r)

/-- 一步推进，写成"结构版左边 + 零公理载体右边"：燃料对齐（`r - m ≤ f`）是前提。
    注意：这条要付一次过路费——对齐两侧燃料必须借 `scF_eq_subCnt`（强归纳），故它带 `Classical.choice`。
    真正的零公理件是 `scF` / `subCntS` / `scF_step` / `scF_stop` 这四样。 -/
theorem subCntS_step {m r f : Nat} (hm : 0 < m) (hr : m ≤ r) (hf : r - m ≤ f) :
    scF m (f + 1) r = 1 + subCntS m (r - m) := by
  rw [scF_step hm hr]
  congr 1
  exact (scF_eq_subCnt hm (r - m) f hf).trans (subCntS_eq_subCnt hm (r - m)).symm

#print axioms O14.scF
#print axioms O14.subCntS
#print axioms O14.scF_step
#print axioms O14.subCntS_step
#print axioms O14.scF_stop
#print axioms O14.subCntS_eq_subCnt


/-! ## 补丁区 XIX：`-1 : ∅ : 0 : 1`——起点之前的四格

  这四格不是四个数，是**截断减法在 `Nat` 边界上的四种动作**。每格一条零公理事实：

  · `-1`  ：截断折叠——"减一"与"减零"同像（`0 - 1 = 0 - 0`），域外元素被域压平；
  · `∅`   ：无原像——没有任何自然数 `x` 满足 `x + 1 = 0`，这一格在域内取不到元素；
  · `0`   ：吸收元——`n - 0 = n`，减零不动；
  · `1`   ：唯一原像——`n + 1 = 1` 只可能来自 `n = 0`，唯一不塌的点。

  四格的关系不是等号，是**四种不同的边界动作**：折叠 / 空 / 不动 / 唯一。
-/

/-- 格 `-1`：截断折叠。"减一"与"减零"在 `Nat` 里同像。 -/
theorem z19_collapse : 0 - 1 = 0 - 0 := rfl

/-- 格 `∅`：无原像。没有任何自然数加上 1 等于 0。 -/
theorem z19_no_preimage : ¬ ∃ x : Nat, x + 1 = 0 := fun ⟨_, hx⟩ => Nat.noConfusion hx

/-- 格 `0`：吸收元。 -/
theorem z19_absorb (n : Nat) : n - 0 = n := Nat.sub_zero n

/-- 格 `1`：唯一原像。`n + 1 = 1` 只来自 `n = 0`。 -/
theorem z19_one_unique {n : Nat} (h : n + 1 = 1) : n = 0 := Nat.succ.inj h

#print axioms O14.z19_collapse
#print axioms O14.z19_no_preimage
#print axioms O14.z19_absorb
#print axioms O14.z19_one_unique


/-! ## 补丁区 XX："开口"在 Lean 里是什么

  问：`0` 在开口的那一刻变成 `1`——"开口"对应哪个动作？

  答（本区用定理钉死）：**开口 = 一次构造子应用**，语法上就是 `+1` 的那一步。
  它既不是 `#eval`（那是落定后的读数），也不是编译器生成方程引理（那是收据）。
  判定"开口过"这件事，靠的是定义相等 `rfl`，因此零公理。

  三个动作分工：
  · 开口  = 写 `Nat.succ`（即 `+1`）
  · 落定  = `rfl`（定义相等，内核自己归约）
  · 读数  = `#eval`
  · 收据  = `termination_by` 生成的方程引理（带 `Quot.sound`，见补丁区 XVII）
-/

/-- 开口一步：`Nat.succ 0` 就是 `1`，靠 `rfl` 判，不靠 `#eval` / `decide` / `omega`。 -/
theorem k_open_is_rfl : Nat.succ 0 = 1 := rfl

/-- 开口是单向的：没有哪次开口能落回 `0`（`∅` 没有完成态）。 -/
theorem k_open_ne_zero (n : Nat) : Nat.succ n ≠ 0 := fun h => Nat.noConfusion h

/-- 二分：每个自然数，要么是"没开口的 `0`"，要么是"开过口的产物"。 -/
theorem k_zero_or_succ (n : Nat) : n = 0 ∨ ∃ m, n = Nat.succ m := by
  cases n with
  | zero => exact Or.inl rfl
  | succ m => exact Or.inr ⟨m, rfl⟩

/-- 落定靠内核归约：`subCntS 3 100 = 33` 用 `rfl` 直接过，不用 `decide`、不用 `omega`。 -/
theorem k_kernel_reduces : subCntS 3 100 = 33 := rfl

#print axioms O14.k_open_is_rfl
#print axioms O14.k_open_ne_zero
#print axioms O14.k_zero_or_succ
#print axioms O14.k_kernel_reduces


/-! ## 补丁区 XXI：符号 ↔ 事实的桥

  上一轮留下的问题："`#eval` 给出 `true`，但 `true` 是不是事实？"——若这条路没有结算器，
  它就是 `∅`。本节把它做成一条定理：**标准除尽判据（事实侧，可人工核）⇔ 减法判据（符号侧，机器跑）**。

  有了这条，`isPrimeSub n = true` 就能翻成一句可独立陈述、可人工核的话：`n` 没有非平凡因子。
  桥本身要付三条公理的税（沿用 `compositeSub_iff_dvd` 与 `battlePrime_iff_isPrimeSub`），
  但它存在，所以"符号无法对应事实"这句话在本文件里不成立——**缺的从来不是结算器，是桥。**
-/

/-- 奇数不可能是 4（`modBySub 2 4 = 0`）。 -/
theorem isOddSub_ne_four {n : Nat} (h : IsOddSub n) : n ≠ 4 := by
  intro hn
  subst hn
  unfold IsOddSub at h
  rw [modBySub_two_four] at h
  exact Nat.zero_ne_one h

/-- 标准判据 ⇔ 减法判据（在域内：`3 ≤ n` 且奇数）。 -/
theorem isPrimeStd_iff_battle {n : Nat} (h3 : 3 ≤ n) (ho : IsOddSub n) :
    IsPrimeStd n ↔ BattlePrime n := by
  constructor
  · rintro ⟨-, hstd⟩
    refine ⟨h3, ho, ?_⟩
    intro hc
    have hne4 : n ≠ 4 := fun h => isOddSub_ne_four ho h
    obtain ⟨d, hd1, hdn, hddvd⟩ := (compositeSub_iff_dvd h3 hne4).mp hc
    rcases hstd d hddvd with h | h
    · omega
    · omega
  · rintro ⟨-, -, hnc⟩
    refine ⟨by omega, ?_⟩
    intro d hdvd
    by_cases h1 : d = 1
    · exact Or.inl h1
    by_cases hn : d = n
    · exact Or.inr hn
    exfalso
    have hd0 : d ≠ 0 := by
      intro h
      subst h
      obtain ⟨c, hc⟩ := hdvd
      rw [Nat.zero_mul] at hc
      omega
    have hd1 : 1 < d := by omega
    have hdn : d < n := by
      have hle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      omega
    have hne4 : n ≠ 4 := fun h => isOddSub_ne_four ho h
    exact hnc ((compositeSub_iff_dvd h3 hne4).mpr ⟨d, hd1, hdn, hdvd⟩)

/-- **桥**：标准判据 ⇔ 减法判据的输出是 `true`。 -/
theorem isPrimeStd_iff_isPrimeSub {n : Nat} (h3 : 3 ≤ n) (ho : IsOddSub n) :
    IsPrimeStd n ↔ isPrimeSub n = true := by
  have hb := isPrimeStd_iff_battle h3 ho
  have ht := battlePrime_iff_isPrimeSub (n := n)
  constructor
  · intro h
    exact (ht.mp (hb.mp h)).2.2
  · intro h
    exact hb.mpr (ht.mpr ⟨h3, ho, h⟩)

#print axioms O14.isOddSub_ne_four
#print axioms O14.isPrimeStd_iff_battle
#print axioms O14.isPrimeStd_iff_isPrimeSub


/-! ## 补丁区 XXII：「道生一」在 Lean 里的真实位置

  命题：`∅` 能推出一切，但生不出一个。

  · 消去规则在：`Empty → C` 对任意命题 `C` 成立（`Empty.elim`）；
  · 引入规则不在：`Empty` 里一个项都没有（`¬ Nonempty Empty`）。

  所以"道生一"不是定理，是**被禁止的推理方向**：`Empty.elim` 只能往命题走，不能往项走。
  "能推出一切、生不出一个"——这是"道"在机器里的确切形状，不是比喻。

  同时否掉一句常被混进来的话："符号就是它所指的东西"。
  机器给的最强版本是：**两棵不同的符号树可以有同一个指称，判定这件事的动作叫定义相等（`rfl`）。**
  若符号本身就是所指，`rfl` 就不再是一个动作，整个引擎的活就没了。
-/

/-- 道能推出一切：空类型的消去规则。 -/
theorem dao_elim (C : Prop) : Empty → C := fun h => Empty.elim h

/-- 道里没有一个项：空类型没有引入规则，也没有见证。 -/
theorem dao_no_witness : ¬ Nonempty Empty := fun h => h.elim (fun x => Empty.elim x)

/-- 符号不是所指：`Nat.succ 0` 与 `0 + 1` 是两棵不同的符号树，同一指称，判定靠 `rfl`。 -/
theorem symbols_denote_same : Nat.succ 0 = 0 + 1 := rfl

#print axioms O14.dao_elim
#print axioms O14.dao_no_witness
#print axioms O14.symbols_denote_same


/-! ## 补丁区 XXIII：桥第一次干活（不是算出来，是推出来）

  桥 `isPrimeStd_iff_isPrimeSub` 造出来之后一直没被用过。本区给它第一个用例：

  · 事实侧：`7 ∣ 91`，所以 `¬ IsPrimeStd 91`；
  · 经桥：`isPrimeStd_iff_isPrimeSub` 把它翻成 `isPrimeSub 91 = false`；
  · 独立侧：不经过桥，直接用 `isPrimeSub_correct_sub` 也算出 `isPrimeSub 91 = false`。

  两条路到同一个符号值——**这就是"符号 ↔ 事实"的第一次双向对撞**，不是单边叙述。
-/

/-- 91 是奇数：`91 = 2 * 44 + 3`。 -/
theorem odd_91 : IsOddSub 91 := by
  have h := modBySub_two_odd 44
  have he : 2 * 44 + 3 = 91 := by decide
  rw [he] at h
  exact h

/-- 91 是合数（减法版）：7 能整除它。 -/
theorem composite_91 : IsCompositeSub 91 :=
  dvd_imp_compositeSub (n := 91) (d := 7) (by decide) (by decide) ⟨13, by decide⟩ (by decide)

/-- 事实侧：标准判据下 91 不是素数。 -/
theorem std_91_false : ¬ IsPrimeStd 91 := by
  rintro ⟨-, hstd⟩
  have h7 : (7 : Nat) ∣ 91 := ⟨13, by decide⟩
  rcases hstd 7 h7 with h | h <;> omega

/-- 经桥：`¬ IsPrimeStd 91` ⟹ `isPrimeSub 91 = true` 不成立。 -/
theorem not_isPrimeSub_91 : isPrimeSub 91 ≠ true := by
  intro ht
  exact ((isPrimeSub_correct_sub (by decide) odd_91).mp ht) composite_91

/-- 符号侧落定：`isPrimeSub 91 = false`。 -/
theorem isPrimeSub_91 : isPrimeSub 91 = false := by
  cases hv : isPrimeSub 91 with
  | true => exact absurd hv not_isPrimeSub_91
  | false => rfl

/-- **桥第一次干活**：从"7 整除 91"这条事实，经桥推出符号值 `false`。 -/
theorem std_91_false_via_bridge : ¬ IsPrimeStd 91 := by
  intro hs
  have hp : isPrimeSub 91 = true := (isPrimeStd_iff_isPrimeSub (by decide) odd_91).mp hs
  rw [isPrimeSub_91] at hp
  exact Bool.noConfusion hp

#print axioms O14.odd_91
#print axioms O14.composite_91
#print axioms O14.std_91_false
#print axioms O14.std_91_false_via_bridge
#print axioms O14.isPrimeSub_91


/-! ## 补丁区 XXIV：从 n = 1 到一般（样本升级成全称）

  补丁区 XXIII 只有一个数（91）。本区把它升级成定理：

  · `std_false_of_dvd`：**任何**有真因子的数都不是素数（事实侧，全称）；
  · `isPrimeSub_false_of_dvd`：域内含奇数，有真因子 ⟹ 减法判据的输出是 `false`（符号侧，全称）。

  91 从此是这两个全称定理的**实例**，不是独立见证。
-/

/-- 事实侧全称：有真因子 ⟹ 不是素数（标准判据）。 -/
theorem std_false_of_dvd {n d : Nat} (h1 : 1 < d) (h2 : d < n) (hd : d ∣ n) :
    ¬ IsPrimeStd n := by
  rintro ⟨-, hstd⟩
  rcases hstd d hd with h | h <;> omega

/-- 符号侧全称：域内奇数、有真因子 ⟹ 减法判据输出 `false`。 -/
theorem isPrimeSub_false_of_dvd {n d : Nat} (h3 : 3 ≤ n) (ho : IsOddSub n)
    (h1 : 1 < d) (h2 : d < n) (hd : d ∣ n) : isPrimeSub n = false := by
  have hc : IsCompositeSub n := dvd_imp_compositeSub h1 h2 hd (isOddSub_ne_four ho)
  have hnt : isPrimeSub n ≠ true := fun ht => ((isPrimeSub_correct_sub h3 ho).mp ht) hc
  cases hv : isPrimeSub n with
  | true => exact absurd hv hnt
  | false => rfl

/-- 91 作为实例（事实侧）：不再单独证。 -/
theorem std_91_false_inst : ¬ IsPrimeStd 91 :=
  std_false_of_dvd (n := 91) (d := 7) (by decide) (by decide) ⟨13, by decide⟩

/-- 91 作为实例（符号侧）：不再单独证。 -/
theorem isPrimeSub_91_inst : isPrimeSub 91 = false :=
  isPrimeSub_false_of_dvd (n := 91) (d := 7) (by decide) odd_91 (by decide) (by decide)
    ⟨13, by decide⟩

#print axioms O14.std_false_of_dvd
#print axioms O14.isPrimeSub_false_of_dvd
#print axioms O14.std_91_false_inst
#print axioms O14.isPrimeSub_91_inst


/-- 9 是奇数：`9 = 2 * 3 + 3`。 -/
theorem odd_9 : IsOddSub 9 := by
  have h := modBySub_two_odd 3
  have he : 2 * 3 + 3 = 9 := by decide
  rw [he] at h
  exact h

/-- 9 作为实例：**平方数**，真因子恰好是 `√9`——91 走不到的那条边界。 -/
theorem isPrimeSub_9_inst : isPrimeSub 9 = false :=
  isPrimeSub_false_of_dvd (n := 9) (d := 3) (by decide) odd_9 (by decide) (by decide)
    ⟨3, by decide⟩

/-- 15 是奇数：`15 = 2 * 6 + 3`。 -/
theorem odd_15 : IsOddSub 15 := by
  have h := modBySub_two_odd 6
  have he : 2 * 6 + 3 = 15 := by decide
  rw [he] at h
  exact h

/-- 15 作为实例：`3 ∣ 15`。 -/
theorem isPrimeSub_15_inst : isPrimeSub 15 = false :=
  isPrimeSub_false_of_dvd (n := 15) (d := 3) (by decide) odd_15 (by decide) (by decide)
    ⟨5, by decide⟩

#print axioms O14.isPrimeSub_9_inst
#print axioms O14.isPrimeSub_15_inst


/-! ## 补丁区 XXV：合数 ⟺ 真因子，唯一例外是 4（而 4 在域外）

  一直没说清的一件事：`IsCompositeSub` `（∃ m, 2 ≤ m ∧ 3 ≤ subCnt m n ∧ rem m n = 0）`
  跟数学上的"有真因子"是不是一回事？

  答案：**是一回事，唯一例外 n = 4**——它有真因子 2，但 `3 * 2 = 6 > 4`，减法判据不认它。
  而 4 是偶数，被 `IsOddSub` 挡在域外。**域取奇数的理由在这里，不在审美。**
-/

/-- 减法合数 ⟺ 有真因子（除 n = 4）。 -/
theorem compositeSub_iff_proper_dvd {n : Nat} (h4 : n ≠ 4) :
    IsCompositeSub n ↔ ∃ d : Nat, 1 < d ∧ d < n ∧ d ∣ n := by
  constructor
  · rintro ⟨m, hm2, hm3, hrem⟩
    have hmpos : 0 < m := by omega
    obtain ⟨c, hc⟩ := (rem_zero_iff_dvd hmpos n).1 hrem
    have hspec := (subCnt_spec (m := m) (r := n) hmpos).1
    rw [hrem, Nat.add_zero] at hspec
    have hmul : 3 * m ≤ subCnt m n * m := Nat.mul_le_mul_right m hm3
    rw [← hspec] at hmul
    exact ⟨m, by omega, by omega, ⟨c, by rw [hc, Nat.mul_comm]⟩⟩
  · rintro ⟨d, h1, h2, hd⟩
    exact dvd_imp_compositeSub h1 h2 hd h4

/-- 4 的真因子确实存在（2）。 -/
theorem four_proper_dvd : ∃ d : Nat, 1 < d ∧ d < 4 ∧ d ∣ 4 :=
  ⟨2, by decide, by decide, ⟨2, by decide⟩⟩

/-- 但减法判据不认 4 是合数：`3 * 2 = 6 > 4`。 -/
theorem not_compositeSub_four : ¬ IsCompositeSub 4 := by
  rintro ⟨m, hm2, hm3, hrem⟩
  have hmpos : 0 < m := by omega
  have hspec := (subCnt_spec (m := m) (r := 4) hmpos).1
  rw [hrem, Nat.add_zero] at hspec
  have hmul : 3 * m ≤ subCnt m 4 * m := Nat.mul_le_mul_right m hm3
  rw [← hspec] at hmul
  omega

/-- 域内（奇数）没有这个例外，等价无一例外成立。 -/
theorem compositeSub_iff_proper_dvd_of_odd {n : Nat} (ho : IsOddSub n) :
    IsCompositeSub n ↔ ∃ d : Nat, 1 < d ∧ d < n ∧ d ∣ n :=
  compositeSub_iff_proper_dvd (isOddSub_ne_four ho)

/-- 减法判据双向：`isPrimeSub n = true` ⟺ 域内没有任何真因子。 -/
theorem isPrimeSub_iff_no_proper_dvd {n : Nat} (h3 : 3 ≤ n) (ho : IsOddSub n) :
    isPrimeSub n = true ↔ ¬ ∃ d : Nat, 1 < d ∧ d < n ∧ d ∣ n := by
  rw [isPrimeSub_correct_sub h3 ho]
  exact not_congr (compositeSub_iff_proper_dvd_of_odd ho)

/-- 121 是奇数：`121 = 2 * 59 + 3`。 -/
theorem odd_121 : IsOddSub 121 := by
  have h := modBySub_two_odd 59
  have he : 2 * 59 + 3 = 121 := by decide
  rw [he] at h
  exact h

/-- 121 作为实例：`11 * 11`，真因子等于 `√121`。 -/
theorem isPrimeSub_121_inst : isPrimeSub 121 = false :=
  isPrimeSub_false_of_dvd (n := 121) (d := 11) (by decide) odd_121 (by decide) (by decide)
    ⟨11, by decide⟩

#print axioms O14.compositeSub_iff_proper_dvd
#print axioms O14.not_compositeSub_four
#print axioms O14.compositeSub_iff_proper_dvd_of_odd
#print axioms O14.isPrimeSub_iff_no_proper_dvd
#print axioms O14.isPrimeSub_121_inst


/-! ## 补丁区 XXVI：桥不需要被假设——它有第二条来路

  桥 `isPrimeStd_iff_isPrimeSub` 原来的来路是 `交素数型 → isPrimeSub`（一条内部路线）。
  本区给出**第二条完全不同的来路**：两层各自都等价于同一个中间项「无真因子」，
  于是桥是**传递**出来的，不是假设出来的。

  · 事实层：`std_iff_no_proper_dvd`（IsPrimeStd ⟺ 无真因子）；
  · 符号层：`isPrimeSub_iff_no_proper_dvd`（判据输出 true ⟺ 无真因子）；
  · 传递：`bridge_by_shared` 走中间项得到同一条桥；
  · 对撞：`bridge_routes_agree` —— 两条来路给出**同一个证明对象**（证明无关，零公理）。
-/

/-- 事实层：标准素数 ⟺ 没有任何真因子。 -/
theorem std_iff_no_proper_dvd {n : Nat} (h2 : 2 ≤ n) :
    IsPrimeStd n ↔ ¬ ∃ d : Nat, 1 < d ∧ d < n ∧ d ∣ n := by
  constructor
  · rintro ⟨-, hstd⟩ ⟨d, h1, hlt, hd⟩
    rcases hstd d hd with h | h <;> omega
  · intro hne
    refine ⟨h2, ?_⟩
    intro d hd
    rcases d with _ | _ | d
    · obtain ⟨c, hc⟩ := hd
      rw [Nat.zero_mul] at hc
      omega
    · exact Or.inl rfl
    · right
      have hle : Nat.succ (Nat.succ d) ≤ n := Nat.le_of_dvd (by omega) hd
      rcases Nat.lt_or_ge (Nat.succ (Nat.succ d)) n with h | h
      · exact absurd ⟨_, by omega, h, hd⟩ hne
      · omega

/-- 桥的第二条来路：走共享中间项「无真因子」。 -/
theorem bridge_by_shared {n : Nat} (h3 : 3 ≤ n) (ho : IsOddSub n) :
    IsPrimeStd n ↔ isPrimeSub n = true :=
  (std_iff_no_proper_dvd (by omega)).trans (isPrimeSub_iff_no_proper_dvd h3 ho).symm

/-- 「相等」这一步本身零公理：同一个命题的两条证明恒等，不需 `propext`。
    （`bridge_routes_agree` 的三件套来自被它引用的两条桥证明，不来自这一步。） -/
theorem proof_irrel_free (p : Prop) (a b : p) : a = b := Subsingleton.elim _ _

/-- 两条来路给出同一个证明对象（证明无关）。 -/
theorem bridge_routes_agree {n : Nat} (h3 : 3 ≤ n) (ho : IsOddSub n) :
    isPrimeStd_iff_isPrimeSub h3 ho = bridge_by_shared h3 ho :=
  Subsingleton.elim _ _

/-- 事实侧否定直接落到符号值 `false`：不需要给因子。 -/
theorem isPrimeSub_eq_false_of_not_std {n : Nat} (h3 : 3 ≤ n) (ho : IsOddSub n)
    (h : ¬ IsPrimeStd n) : isPrimeSub n = false := by
  have hnt : isPrimeSub n ≠ true := fun ht => h ((isPrimeStd_iff_isPrimeSub h3 ho).mpr ht)
  cases hv : isPrimeSub n with
  | true => exact absurd hv hnt
  | false => rfl

/-- 77 是奇数：`77 = 2 * 37 + 3`。 -/
theorem odd_77 : IsOddSub 77 := by
  have h := modBySub_two_odd 37
  have he : 2 * 37 + 3 = 77 := by decide
  rw [he] at h
  exact h

/-- 77 走新路：只给"7 整除 77"，直接拿符号值。 -/
theorem isPrimeSub_77_inst : isPrimeSub 77 = false :=
  isPrimeSub_eq_false_of_not_std (by decide) odd_77
    (std_false_of_dvd (n := 77) (d := 7) (by decide) (by decide) ⟨11, by decide⟩)

#print axioms O14.proof_irrel_free
#print axioms O14.std_iff_no_proper_dvd
#print axioms O14.bridge_by_shared
#print axioms O14.bridge_routes_agree
#print axioms O14.isPrimeSub_eq_false_of_not_std
#print axioms O14.isPrimeSub_77_inst


/-! ## 补丁区 XXVII：只用减法的"素数对计数器"，并由内核算出命题紧点的值

  台面那条命题（`anfo-comet-multiplicity-five`）的计数用的是 `p.Prime ∧ (2n−p).Prime`，即乘法定义。
  本区给一个**纯减法**版本：`dvdS` 用 `subCntS`（反复减法）判定整除，`isPrimeS` 只用 `-` 判定素数，
  `pairsFrom` 从 2 加到 n 数对数。全部结构递归，零公理，可 `#eval`。
  然后让**内核自己算**出紧点 n = 79 的值。
-/

/-- 减法整除判定：`subCntS m n * m = n`（`subCntS` 是零公理的结构递归减法计数）。 -/
def dvdS (m n : Nat) : Bool := decide (subCntS m n * m = n)

/-- 只减不除的试除循环：m 从 3 起、每步 +2，燃料用完即停。 -/
def primeLoop (n : Nat) (m : Nat) : Nat → Bool
  | 0 => true
  | f + 1 =>
      if m * m > n then true
      else if dvdS m n then false
      else primeLoop n (m + 2) f

/-- 纯减法判素（域内：奇、≥ 3；域外一律 `false`）。 -/
def isPrimeS (n : Nat) : Bool :=
  if n < 3 then false else if dvdS 2 n then false else primeLoop n 3 n

/-- 纯减法数素数对：p 从 2 数到 n，取 p ≤ 2n − p，两边都判素则计 1。 -/
def pairsFrom (n : Nat) (p : Nat) : Nat → Nat
  | 0 => 0
  | f + 1 =>
      if p > n then 0
      else (if isPrimeS p && isPrimeS (2 * n - p) then 1 else 0) + pairsFrom n (p + 1) f

set_option maxRecDepth 1000000

/-- 命题紧点：`2 * 79 = 158`，纯减法数出 5 对 —— 由内核 `decide` 判定。 -/
theorem comet79_by_sub : pairsFrom 79 2 79 = 5 := by decide

/-- 同一件事，零公理对照：`isPrimeS` 在 97 / 91 上的值。 -/
theorem isPrimeS_97 : isPrimeS 97 = true := by decide
theorem isPrimeS_91 : isPrimeS 91 = false := by decide

#eval isPrimeS 97
#eval isPrimeS 91
#eval pairsFrom 79 2 79

#print axioms O14.dvdS
#print axioms O14.isPrimeS
#print axioms O14.pairsFrom
#print axioms O14.comet79_by_sub
#print axioms O14.isPrimeS_97
#print axioms O14.isPrimeS_91


/-! ## 补丁区 XXVIII：把"77 到 N 每个 n 至少 5 对"从 C++ 枚举搬进内核（有界全称）

  XXVII 只钉了单点 n = 79。这一区把"一段区间内全成立"写成 `Bool` 递归，
  交给 `decide` 判，于是"≥ 5 在这段上处处成立"成为内核定理，而不是脚本输出。
  **这只是有界全称，不是 `∀ n ≥ 77`** —— 全称仍需燃料预算，本区不假装做到。
-/

/-- 有界全称：`lo` 到 `lo + k` 每个 n 的对数都 ≥ `bound`。 -/
def allAtLeast (lo bound : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => decide (bound ≤ pairsFrom (lo + k) 2 (lo + k)) && allAtLeast lo bound k

/-- 有界区间上的最小对数。 -/
def minPairsFrom (lo : Nat) : Nat → Nat
  | 0 => pairsFrom lo 2 lo
  | k + 1 => min (pairsFrom (lo + k) 2 (lo + k)) (minPairsFrom lo k)

set_option maxHeartbeats 8000000

/-- 不足点：`n = 76` 只有 4 对（阈值 77 之所以是 77）。 -/
theorem pairs76_by_sub : pairsFrom 76 2 76 = 4 := by decide

/-- 有界全称：`77 ≤ n ≤ 116` 的 40 个 n，全部至少 5 对。（K 更大的实测成本见表 XXVIII 注） -/
theorem five_on_77_to_116 : allAtLeast 77 5 40 = true := by decide

/-- 且这段上的最小值恰是 5（5 不只是下界，是真取到的值）。 -/
theorem min_77_to_116 : minPairsFrom 77 39 = 5 := by decide

#print axioms O14.allAtLeast
#print axioms O14.minPairsFrom
#print axioms O14.pairs76_by_sub
#print axioms O14.five_on_77_to_116
#print axioms O14.min_77_to_116


/-! ## 补丁区 XXIX：第一个**不用枚举**的计数下界

  XXVII 是单点、XXVIII 是 40 点枚举，两者都靠"把每个 n 算一遍"。
  这一区给一条通用定理：**只要有一个见证 q（q ≤ n，且 q 与 2n−q 都判素），对数就至少是 1。**
  归纳走燃料，不走枚举；对任意 n 成立。
  推论：任何域内素数 n，对角对 (n, n) 就是一个见证，于是 2n 至少有一对。
-/

/-- 一步展开：燃料 `f + 1` 时先判 `p`，再把 `p + 1` 交给 `f`。 -/
theorem pairsFrom_succ (n p f : Nat) :
    pairsFrom n p (f + 1)
      = (if p > n then 0
         else (if (isPrimeS p && isPrimeS (2 * n - p)) = true then 1 else 0)
              + pairsFrom n (p + 1) f) := rfl

/-- `k + m - m = k`：零公理路径（`Nat.add_sub_cancel` 会带 `propext`）。 -/
theorem add_sub_self (k : Nat) : ∀ m, k + m - m = k
  | 0 => rfl
  | m + 1 => by
      rw [Nat.add_succ, Nat.succ_sub_succ]
      exact add_sub_self k m

/-- `2 * n - n = n`：对角对 `(n, n)` 的算术前提。 -/
theorem two_mul_sub_self (n : Nat) : 2 * n - n = n := by
  rw [Nat.two_mul]
  exact add_sub_self n n

/-- 扫描引理：若 `q` 是见证，则从 `p` 扫到 `q`（燃料够）必得 ≥ 1。 -/
theorem scan {n q : Nat} (hqn : q ≤ n)
    (hcond : (isPrimeS q && isPrimeS (2 * n - q)) = true) :
    ∀ (p f : Nat), p ≤ q → q - p ≤ f → 1 ≤ pairsFrom n p (f + 1) := by
  intro p f
  induction f generalizing p with
  | zero =>
      intro hp hsub
      have hzero : q - p = 0 := Nat.le_zero.mp hsub
      have hqp : q ≤ p := Nat.le_of_sub_eq_zero hzero
      have hpq : p = q := Nat.le_antisymm hp hqp
      rw [hpq, pairsFrom_succ]
      have hlt : ¬ (q > n) := Nat.not_lt.mpr hqn
      rw [if_neg hlt, if_pos hcond]
      exact Nat.le_add_right 1 _
  | succ f ih =>
      intro hp hsub
      rw [pairsFrom_succ]
      have hlt : ¬ (p > n) := Nat.not_lt.mpr (Nat.le_trans hp hqn)
      rw [if_neg hlt]
      by_cases hpq : p = q
      · rw [hpq, if_pos hcond]
        exact Nat.le_add_right 1 _
      · have hplt : p < q := Nat.lt_of_le_of_ne hp hpq
        have hsub2 : q - (p + 1) ≤ f := by
          rw [Nat.sub_succ, ← Nat.succ_sub_one f]
          exact Nat.sub_le_sub_right hsub 1
        have hstep : 1 ≤ pairsFrom n (p + 1) (f + 1) :=
          ih (p + 1) (Nat.succ_le_of_lt hplt) hsub2
        exact Nat.le_trans hstep (Nat.le_add_left _ _)

/-- **通用下界**：任意见证给至少一对。不枚举。 -/
theorem pairsFrom_ge_one_of_witness {n q : Nat} (hq : 2 ≤ q) (hqn : q ≤ n)
    (hcond : (isPrimeS q && isPrimeS (2 * n - q)) = true) :
    1 ≤ pairsFrom n 2 n := by
  have hq2 : 2 ≤ n := Nat.le_trans hq hqn
  have h0n : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq2
  have hA : q - 2 ≤ n - 2 := Nat.sub_le_sub_right hqn 2
  have hB : n - 2 ≤ n - 1 := by
    rw [Nat.sub_succ]
    exact Nat.sub_le (n - 1) 1
  have hsub : q - 2 ≤ n - 1 := Nat.le_trans hA hB
  have h := scan hqn hcond 2 (n - 1) hq hsub
  have hpr : n - 1 + 1 = n := by
    cases n with
    | zero => exact absurd h0n (Nat.lt_irrefl 0)
    | succ k => rfl
  rwa [hpr] at h

/-- 推论：域内素数 `n` 自带对角见证 `(n, n)`，于是 `2n` 至少一对。 -/
theorem pairs_ge_one_of_prime {n : Nat} (h2 : 2 ≤ n) (hp : isPrimeS n = true) :
    1 ≤ pairsFrom n 2 n := by
  refine pairsFrom_ge_one_of_witness (q := n) h2 (Nat.le_refl n) ?_
  rw [two_mul_sub_self n]
  rw [hp]
  rfl

/-- 用例：97 是域内素数（`isPrimeS_97`），所以 194 至少一对。 -/
theorem pairs_ge_one_at_97 : 1 ≤ pairsFrom 97 2 97 :=
  pairs_ge_one_of_prime (by decide) isPrimeS_97

#eval pairsFrom 97 2 97

#print axioms O14.pairsFrom_succ
#print axioms O14.add_sub_self
#print axioms O14.two_mul_sub_self
#print axioms O14.scan
#print axioms O14.pairsFrom_ge_one_of_witness
#print axioms O14.pairs_ge_one_of_prime
#print axioms O14.pairs_ge_one_at_97



/-! ## 补丁区 XXX：`5 ≤` 那一格不是没做完，是它比 Goldbach 还硬

  XXIX 只做到 `1 ≤ pairsFrom n 2 n`（有见证就至少一对）。原计划的"下界 5"是
  `∀ n, 77 ≤ n → 5 ≤ pairsFrom n 2 n`。本区不假装做出来，而是把它**变成定理**：

  · `goldbach_154_of_five`：若那条 `5` 成立，则每个 `2n`（`n ≥ 77`）都能写成两个判素数之和
    —— 这正是 Goldbach 在 154 以上的那一半；
  · `one_of_goldbach`：反方向，Goldbach 只推得动 `1 ≤`。

  两侧一夹，结论是死的：`1` 那一格 = Goldbach 的强度，`5` 比它严格更硬。
  所以"下界 5"不是待办，是**开问题**；能机器做的只有有界全称（XXVIII）与见证式下界（XXIX）。
  本区顺手补上 XXIX 缺的反向：计数为正 ⟹ 见证存在（`exists_witness_of_pos`）。
-/

theorem add_sub_of_le : ∀ (k m : Nat), k ≤ m → k + (m - k) = m
  | 0, m, _ => by rw [Nat.zero_add, Nat.sub_zero]
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, m + 1, h => by
      rw [Nat.succ_sub_succ, Nat.succ_add]
      have hk : k ≤ m := Nat.le_of_succ_le_succ h
      rw [add_sub_of_le k m hk]

theorem exists_witness_of_pos : ∀ (n p f : Nat), 1 ≤ pairsFrom n p f →
    ∃ q, p ≤ q ∧ q ≤ n ∧ (isPrimeS q && isPrimeS (2 * n - q)) = true
  | n, p, 0, h => by
      have h0 : pairsFrom n p 0 = 0 := rfl
      rw [h0] at h
      exact absurd h (by decide)
  | n, p, f + 1, h => by
      rw [pairsFrom_succ] at h
      by_cases hpn : p > n
      · rw [if_pos hpn] at h
        exact absurd h (by decide)
      · rw [if_neg hpn] at h
        by_cases hc : (isPrimeS p && isPrimeS (2 * n - p)) = true
        · rw [if_pos hc] at h
          exact ⟨p, Nat.le_refl p, Nat.le_of_not_lt hpn, hc⟩
        · rw [if_neg hc] at h
          have h' : 1 ≤ pairsFrom n (p + 1) f := by
            rw [Nat.zero_add] at h
            exact h
          obtain ⟨q, h1, h2, h3⟩ := exists_witness_of_pos n (p + 1) f h'
          exact ⟨q, Nat.le_trans (Nat.le_succ p) h1, h2, h3⟩

theorem and_left_true {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false =>
      rw [Bool.false_and] at h
      exact absurd h (by decide)
  | true => rfl

theorem and_right_true {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false =>
      rw [Bool.false_and] at h
      exact absurd h (by decide)
  | true =>
      rw [Bool.true_and] at h
      exact h

theorem and_eq_true_of {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb, Bool.true_and]

theorem le_two_mul_self (n : Nat) : n ≤ 2 * n := by
  rw [Nat.two_mul]
  exact Nat.le_add_left n n

theorem isPrimeS_ge_three {n : Nat} (h : isPrimeS n = true) : 3 ≤ n := by
  unfold isPrimeS at h
  by_cases hlt : n < 3
  · rw [if_pos hlt] at h
    exact absurd h (by decide)
  · exact Nat.le_of_not_lt hlt

theorem goldbach_154_of_five (H : ∀ n, 77 ≤ n → 5 ≤ pairsFrom n 2 n) :
    ∀ n, 77 ≤ n → ∃ q, q ≤ n ∧ isPrimeS q = true ∧ isPrimeS (2 * n - q) = true
      ∧ q + (2 * n - q) = 2 * n := by
  intro n hn
  have h5 : 5 ≤ pairsFrom n 2 n := H n hn
  have h1 : 1 ≤ pairsFrom n 2 n := Nat.le_trans (by decide : 1 ≤ 5) h5
  obtain ⟨q, _, hqn, hc⟩ := exists_witness_of_pos n 2 n h1
  exact ⟨q, hqn, and_left_true hc, and_right_true hc,
         add_sub_of_le q (2 * n) (Nat.le_trans hqn (le_two_mul_self n))⟩

theorem pairs_ge_one_of_exists (n : Nat)
    (h : ∃ q, 2 ≤ q ∧ q ≤ n ∧ isPrimeS q = true ∧ isPrimeS (2 * n - q) = true) :
    1 ≤ pairsFrom n 2 n := by
  obtain ⟨q, hq, hqn, hp, hpq⟩ := h
  exact pairsFrom_ge_one_of_witness hq hqn (and_eq_true_of hp hpq)

theorem one_of_goldbach
    (G : ∀ n, 77 ≤ n → ∃ q, q ≤ n ∧ isPrimeS q = true ∧ isPrimeS (2 * n - q) = true) :
    ∀ n, 77 ≤ n → 1 ≤ pairsFrom n 2 n := by
  intro n hn
  obtain ⟨q, hqn, hp, hpq⟩ := G n hn
  exact pairs_ge_one_of_exists n ⟨q, Nat.le_trans (by decide : 2 ≤ 3) (isPrimeS_ge_three hp),
                                 hqn, hp, hpq⟩


#print axioms O14.add_sub_of_le
#print axioms O14.exists_witness_of_pos
#print axioms O14.and_left_true
#print axioms O14.and_right_true
#print axioms O14.and_eq_true_of
#print axioms O14.le_two_mul_self
#print axioms O14.isPrimeS_ge_three
#print axioms O14.goldbach_154_of_five
#print axioms O14.pairs_ge_one_of_exists
#print axioms O14.one_of_goldbach

end O14
