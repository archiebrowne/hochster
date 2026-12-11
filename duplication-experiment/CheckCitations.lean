import Lean

open Lean

def referenceName (text : String) : Name :=
  (text.splitOn ".").foldl Name.str .anonymous

def main (args : List String) : IO UInt32 := do
  let [input] := args
    | throw <| IO.userError "usage: CheckCitations.lean results/verdicts.jsonl"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Mathlib }, { module := `Batteries },
    { module := `Lean }, { module := `Std }] {}
  for line in ← IO.FS.lines input do
    let check : Except String (String × String × String) := do
      let row ← Json.parse line
      let id ← row.getObjValAs? String "id"
      let verdict ← row.getObjValAs? String "verdict"
      let declaration ← row.getObjValAs? String "mathlib_declaration"
      return (id, verdict, declaration)
    let .ok (id, verdict, declaration) := check
      | throw <| IO.userError s!"bad verdict row: {line}"
    unless verdict == "none_found" do
      let moduleName := (env.getModuleIdxFor? (referenceName declaration)).map fun idx =>
        env.header.moduleNames[idx.toNat]!
      let allowed := moduleName.any fun name =>
        ["Mathlib", "Batteries", "Init", "Lean", "Std"].contains (name.getRoot.toString)
      let result := Json.mkObj [
        ("id", toJson id),
        ("declaration", toJson declaration),
        ("defining_module", toJson (moduleName.map Name.toString)),
        ("pinned_dependency", toJson allowed)]
      IO.println result.compress
  return 0
