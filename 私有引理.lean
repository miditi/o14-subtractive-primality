import Lean
open Lean
open Lean.Elab.Command

/-!
  私有引理：把 `_private…_simp_1_3` 这类"不是人写名字"的辅助引理，类型打出来。

  为什么需要它：路径搜索器只能给出名字，名字本身不说明它在干什么；
  这些 aux 由编译/化简过程生成，读类型才知道它到底是不是"把某个命题改写成 False"。
-/

/-- 按子串找出所有相关常量，打印类型与（有无）证明体。 -/
def dumpMatching (sub : String) : CommandElabM Unit := do
  let env ← getEnv
  let hits := env.constants.toList.filter (fun (n, _) => (n.toString).contains sub)
  IO.println s!"=== 含 \"{sub}\" 的常量：{hits.length} 个"
  for (n, ci) in hits do
    IO.println s!"· {n}"
    IO.println s!"    type : {ci.type}"
    IO.println s!"    body : {(ci.value? (allowOpaque := true)).isSome}"

run_cmd do
  dumpMatching "sub_ne_zero_of_lt._simp"
  dumpMatching "add_sub_add_right._simp"
