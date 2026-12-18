import Lean
open Lean
open Lean.Elab.Command

/-!
  公理清单：把当前环境里**所有** `axiom` 常量枚举出来，不靠引述。

  用途：把"Lean 只有三条标准公理"这句话变成一次机器清点，
  并顺手看 `funext`、`Classical.choice` 这类名字到底是不是 axiom。
-/

run_cmd do
  let env ← getEnv
  let axs := env.constants.toList.filter (fun (_, ci) => ci.isAxiom)
  IO.println s!"环境内 axiom 常量总数：{axs.length}"
  for (n, _) in axs do
    IO.println s!"  · {n}"

#print axioms funext
#print axioms Classical.choice
#print axioms Quot.sound
#print axioms propext
#print Eq.rec
#print cast_free
