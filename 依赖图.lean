import O14
import Lean
open Lean
open Lean.Elab.Command

/-!
  依赖图：从**内核环境**里抽每条定理的常量闭包（展开后，含宏/notation 落下的常量），
  算"闭包大小 + 名字排序后的滚动哈希"，落到 依赖图.tsv。

  与"扫证明体文本"的区别：宏展开、notation、隐式实例带进来的常量都算进去；
  文本扫描看不见这些。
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

def fingerprint (s : NameSet) : UInt64 :=
  s.toList.foldl (fun acc n => mixHash acc (hash n)) 1469598103934665603

def run : CommandElabM Unit := do
  let env ← getEnv
  let mut rows : Array (String × Nat × UInt64) := #[]
  for (n, ci) in env.constants.toList do
    if n.getPrefix == `O14 && ci matches .thmInfo _ then
      let r := reach env n {} 200000
      rows := rows.push (toString n, r.toList.length, fingerprint r)
  IO.println s!"依赖图：{rows.size} 条定理"
  for (n, c, h) in rows do
    IO.println s!"{n}\t{c}\t{h}"

#eval show CommandElabM Unit from run
