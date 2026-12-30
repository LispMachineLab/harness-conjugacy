import Lean
import HarnessLisp

open Lean

-- Source syntax also covers examples that do not leave named declarations.
-- Comments and string literals cannot match these keyword tokens.
private def checkSource (env : Environment) (mod : Name) : IO Unit := do
  let path := mod.toString.replace "." "/" ++ ".lean"
  let text ← IO.FS.readFile path
  let tree ← Parser.testParseModule env path text
  if let some bad := tree.raw.find? (fun s =>
      s.isAtom && ["axiom", "sorry", "admit"].contains s.getAtomVal) then
    let pos := (FileMap.ofString text).toPosition (bad.getPos?.getD 0)
    throw <| IO.userError s!"{path}:{pos.line}: forbidden token '{bad.getAtomVal}'"

-- Use Lean's elaborated names and direct imports. Inspect every declaration
-- before narrowing the public theorem list to source declarations.
run_cmd do
  let env ← getEnv
  let mut modules := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`HarnessLisp).isPrefixOf mod do continue
    checkSource env mod
    let mut names := #[]
    for c in data.constants do
      if let some .axiom := getOriginalConstKind? env c.name then
        throwError "{mod}: forbidden axiom {c.name}"
      if c.type.hasSorry || (c.value? true).any Expr.hasSorry then
        throwError "{mod}: sorry in {c.name}"
      if wasOriginallyTheorem env c.name && !isPrivateName c.name &&
          !env.isProjectionFn c.name && (← findDeclarationRangesCore? c.name).isSome then
        names := names.push c.name.toString
    let imports := data.imports.map (·.module.toString)
    let info := Json.mkObj [("imports", toJson imports), ("theorems", toJson names)]
    modules := modules.push (mod.toString, info)
  IO.println (Json.mkObj modules.toList).compress
