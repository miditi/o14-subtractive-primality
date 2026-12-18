/-!
# 公理探针：哪条工具带哪条公理

本文件不是定理库，是**测量**：把每一条常用工具单独跑一遍，看它引入三条公理里的哪一条。
判断标准只有一个：`#print axioms` 的输出。
-/

-- ① 纯定义归约
theorem p_rfl : 2 + 2 = 4 := rfl

-- ② 可判定性（内核算布尔）
theorem p_decide : 2 + 2 = 4 := by decide

-- ③ 结构归纳
theorem p_induct : ∀ n : Nat, n + 0 = n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.succ_add, ih]

-- ④ 强递归（Nat.strongRecOn），一个 omega 都不用
theorem p_strongonly (n : Nat) : n + 0 = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => rfl
    | succ k => exact congrArg Nat.succ (ih k (Nat.lt_succ_self k))

-- ④' 强递归 + 一处 omega（分离公理来源）
theorem p_strongomega (n : Nat) : n + 0 = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => rfl
    | succ k => exact congrArg Nat.succ (ih k (by omega))

-- ⑤ omega
theorem p_omega (x y : Nat) (h : x < y) : x ≤ y := by omega

-- ⑥ simp
theorem p_simp (x : Nat) : x + 0 = x := by simp

-- ⑦ 可判定分支（Nat 上的等式，判定过程可算）
theorem p_bycases_nat (x y : Nat) : x = y ∨ x ≠ y := by
  by_cases h : x = y
  · exact Or.inl h
  · exact Or.inr h

-- ⑧ 一般命题上的可判定分支（经典逻辑的入口）
theorem p_bycases_prop (P : Prop) : P ∨ ¬P := by
  by_cases h : P
  · exact Or.inl h
  · exact Or.inr h

-- ⑨ 命题外延（用 propext 直接证一条真命题）
theorem p_propext (P : Prop) (h : P) : True ↔ P := by
  constructor
  · intro _; exact h
  · intro _; trivial

#print axioms p_rfl
#print axioms p_decide
#print axioms p_induct
#print axioms p_strongonly
#print axioms p_strongomega
#print axioms p_omega
#print axioms p_simp
#print axioms p_bycases_nat
#print axioms p_bycases_prop
#print axioms p_propext
