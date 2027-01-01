import Lean
import lineaB118.Extraction

/-! Validate the local theorems and separately parse the proposed native
adapter. Parsing checks syntax only, without resolving the gln imports. -/
open Lean in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `lineaB118.Extraction
    | throwError "missing local proof module"
  let mut count := 0
  for c in env.header.moduleData[idx.toNat]!.constants do
    if c.isUnsafe || c.isPartial then throwError "unsafe declaration: {c.name}"
    unless c.isTheorem || c.isDefinition || (c matches .opaqueInfo _) do continue
    let ax ← collectAxioms c.name
    for a in ax do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "unexpected axiom in {c.name}: {a}"
    if c.name.isInternal || isPrivateName c.name then continue
    count := count + 1
    IO.println s!"{c.name} {ax.toList.mergeSort Name.lt}"
  unless count == 7 do throwError "unexpected declaration count"
  discard <| Lean.Parser.testParseFile env "lineaB118/gln/Weight.lean.in"
  IO.println "Native adapter parsed only. No gln proof was checked here."
