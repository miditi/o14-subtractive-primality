/-
  命题当等式用：propext 到底怎么"用"

  做法：把那件事拆成两步，各给一条最小定理，分别量它们的公理账。
  跑法：`lean 命题当等式.lean`
-/

-- 【第一步：造等式】从一个双向蕴含造出命题之间的等式 —— 收费（propext）
theorem make_eq {p q : Prop} (h : p ↔ q) : p = q := propext h
#print axioms make_eq

-- 【第二步：搬运】手里已经有一条命题等式，把证明搬过去 —— 免费（只有 Eq.rec）
theorem cast_free {p q : Prop} (h : p = q) (hp : p) : q := h ▸ hp
#print axioms cast_free

-- 官方两件套：of_eq_true 就是"搬运"，eq_true 就是"造等式"
#print of_eq_true
#print axioms of_eq_true
#print eq_false'
#print axioms eq_false'

-- 组合起来的实际用法：造 + 搬
theorem demo_use (p : Prop) (hp : p) : p :=
  of_eq_true (eq_true hp)
#print axioms demo_use

-- 对照：只用搬运、不造等式，一句真话也能走完 —— 零公理
theorem demo_cast_only (p : Prop) (h : p = True) (hp : p) : True := h ▸ hp
#print axioms demo_cast_only
