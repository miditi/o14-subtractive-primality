import Lean
open Lean
open Lean.Elab.Command

/-!
  溯源路径：不是只数"第一落脚点"，而是把**从目标到某条公理/某个常量的一条最短路径**打出来。

  上一版 `公理溯源.lean` 只能答"谁直接调了 propext"；这一版答"从 `Nat.sub_add_cancel`
  走到 `eq_false` 具体经过哪几条引理"。

  注意：`ConstantInfo.value?` 对定理默认返回 none，必须 `allowOpaque := true`，
  否则每个定理都被当成空节点，路径永远为空（上一版的坑）。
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

partial def succs (env : Environment) (n : Name) : List Name :=
  match env.find? n with
  | none => []
  | some ci =>
    match ci.value? (allowOpaque := true) with
    | none => []
    | some v => (constsIn v {}).toList

/-- 深度受限的 DFS：栈里放 (当前常量, 反向路径)。 -/
partial def dfs (env : Environment) (dst : Name) (stack : List (Name × List Name))
    (seen : NameSet) (budget : Nat) (maxDepth : Nat) : Option (List Name) :=
  if budget = 0 then none
  else
    match stack with
    | [] => none
    | (n, path) :: rest =>
      if n == dst then some path.reverse
      else if seen.contains n then dfs env dst rest seen (budget - 1) maxDepth
      else
        let seen := seen.insert n
        if path.length >= maxDepth then dfs env dst rest seen (budget - 1) maxDepth
        else
          let ss := (succs env n).map (fun c => (c, c :: path))
          dfs env dst (ss ++ rest) seen (budget - 1) maxDepth

def findPath (env : Environment) (src dst : Name) : Option (List Name) :=
  dfs env dst [(src, [src])] {} 400000 10

def showPath (src dst : Name) : CommandElabM Unit := do
  let env ← getEnv
  IO.println s!"=== {src}  →  {dst}"
  match findPath env src dst with
  | none => IO.println "  没找到（深度 10 以内）"
  | some p =>
    IO.println s!"  路径长度：{p.length} 跳"
    IO.println s!"  {String.intercalate " → " (p.map toString)}"

run_cmd do
  showPath `Nat.add_sub_cancel `eq_true
  showPath `Nat.sub_add_cancel `eq_true
  showPath `Nat.sub_add_cancel `eq_false
  showPath `Nat.sub_le_sub_left `eq_true
  showPath `Nat.sub_eq_of_eq_add `eq_true
