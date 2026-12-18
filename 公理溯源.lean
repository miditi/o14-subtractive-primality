import Lean
open Lean
open Lean.Elab.Command

/-!
  公理溯源：给定一个定理名，找出**第一个直接用到某条公理的常量**。

  用途：`#print axioms` 只告诉你"这个定理最终带了哪些公理"，
  不告诉你"是哪一条引理第一次把它引进来的"。本工具补这一格。
-/

partial def constsIn (e : Expr) (acc : NameSet) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f a => constsIn a (constsIn f acc)
  | .lam _ t b _ => constsIn b (constsIn t acc)
  | .forallE _ t b _ => constsIn b (constsIn t acc)
  | .letE _ t v b _ => constsIn b (constsIn v (constsIn t acc))
  | .mdata _ b => constsIn b acc
  | .proj _ _ b => constsIn b acc
  | _ => acc

partial def reach (env : Environment) (n : Name) (acc : NameSet) (fuel : Nat) : NameSet :=
  if fuel = 0 then acc
  else if acc.contains n then acc
  else
    let acc := acc.insert n
    match env.find? n with
    | none => acc
    | some ci =>
      match ci.value? (allowOpaque := true) with
      | none => acc
      | some v => (constsIn v {}).toList.foldl (fun a c => reach env c a (fuel - 1)) acc

def axiomsIn (env : Environment) (s : NameSet) : Array Name :=
  s.toList.foldl (fun acc n =>
    match env.find? n with
    | some ci => if ci.isAxiom then acc.push n else acc
    | none => acc) #[]

/-- 直接在自己的证明项里出现 `ax` 的常量 = 第一落脚点。 -/
def landingPoints (env : Environment) (s : NameSet) (ax : Name) : Array Name :=
  s.toList.foldl (fun acc n =>
    match env.find? n with
    | some ci =>
      match ci.value? (allowOpaque := true) with
      | some v => if (constsIn v {}).contains ax then acc.push n else acc
      | none => acc
    | none => acc) #[]

def report (target : Name) (ax : Name) : CommandElabM Unit := do
  let env ← getEnv
  let r := reach env target {} 200000
  let axs := axiomsIn env r
  IO.println s!"目标：{target}"
  IO.println s!"  触及常量数：{r.toList.length}"
  IO.println s!"  触及公理：{axs.toList}"
  let lp := landingPoints env r ax
  IO.println s!"  直接用到 {ax} 的常量（第一落脚点）：{lp.size} 个"
  for n in lp do
    IO.println s!"    · {n}"

run_cmd do
  report `Nat.add_sub_cancel `propext
  report `Nat.sub_add_cancel `propext
  report `Nat.sub_le_sub_left `propext
  report `Nat.add_sub_cancel_left `propext
  report `Nat.sub_eq_of_eq_add `propext
  report `Nat.add_sub_add_right `propext
