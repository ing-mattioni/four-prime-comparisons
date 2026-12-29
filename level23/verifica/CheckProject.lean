import Lean
import Lean.Replay

open Lean

/- Run on the root library and every Level23 submodule. Combine their compiled
   declarations for one standard replay over Mathlib, as a supplementary check. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Mathlib}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut i := 0
  for arg in args do
    let m := arg.toName
    let file ← findOLean m
    let mut files := #[file]
    for lev in [OLeanLevel.server, OLeanLevel.private] do
      let extra := lev.adjustFileName file
      if ← extra.pathExists then files := files.push extra
    let parts ← readModuleDataParts files
    let some (mod, _) := parts.back? | throw <| IO.userError "empty module"
    for ci in mod.constants do
      if ci.isUnsafe || ci.isPartial then IO.println s!"Excluded by Lean replay: {ci.name}, unsafe={ci.isUnsafe}, partial={ci.isPartial}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom: {ci.name}"
      if env.contains ci.name then throw <| IO.userError s!"present: {ci.name}"
      cs := cs.insert ci.name ci
    i := i+1
  let n := cs.toList.filter (fun (_,ci) => !ci.isUnsafe && !ci.isPartial) |>.length
  IO.println s!"{i} modules, {cs.size} names, {n} safe and total constants"
  let result ← env.toKernelEnv.replay cs
  for (name, ci) in cs.toList do
    if !ci.isUnsafe && !ci.isPartial && (result.find? name).isNone then
      throw <| IO.userError s!"missing: {name}"
  IO.println "Kernel replay passed."
