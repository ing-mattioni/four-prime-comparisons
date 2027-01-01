import Lean.CoreM
import Lean.Replay

/-!
Batch replay with the Lean 4.35.0 kernel. The input is the complete data
(including the private part) of the listed modules, as in LeanChecker.
Only their external imports are loaded into the starting environment.
Adapted from LeanChecker.lean, copyright 2023 Kim Morrison, Apache 2.0.
-/
open Lean

private def sameProof : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b => a == b
  | _, _ => false

def main : IO Unit := do
  let mut repeats := 0
  let mut skips := 0
  initSearchPath (← findSysroot)
  let mods := (← IO.FS.lines "../verification/core.txt").map String.toName
  let mut base : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for m in mods do
    let f ← findOLean m
    let mut paths := #[f]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let g := level.adjustFileName f
      if ← g.pathExists then paths := paths.push g
    let parts ← readModuleDataParts paths
    if h : 0 < parts.size then
      let data := parts[parts.size-1].1
      for i in data.imports do
        if !mods.contains i.module && !base.any (fun j => j.module == i.module) then
          base := base.push { module := i.module }
      for c in data.constants do
        if c matches .axiomInfo _ then
          throw <| IO.userError s!"axiomatic constant {c.name}"
        if c.isUnsafe || c.isPartial then
          IO.println s!"Excluded from kernel replay: {c.name}"
          skips := skips+1
          continue
        if let some previous := fresh[c.name]? then
          unless sameProof previous c do
            throw <| IO.userError s!"nonidentical duplicate {c.name} in {m}"
          repeats := repeats+1
        if c.getUsedConstantsAsSet.contains `sorryAx then
          throw <| IO.userError s!"placeholder in {c.name}"
        fresh := fresh.insert c.name c
    else throw <| IO.userError s!"empty module {m}"
  IO.println s!"Excluded {skips} unsafe or partial declarations."
  IO.println s!"Merged {repeats} structurally identical theorem declarations."
  IO.println s!"Checking {fresh.size} constants from {mods.size} modules."
  (← IO.getStdout).flush
  let env ← importModules base {}
  for m in mods do
    if (env.getModuleIdx? m).isSome then throw <| IO.userError s!"already loaded {m}"
  for (n, _) in fresh do
    if env.contains n then throw <| IO.userError s!"already loaded {n}"
  discard <| env.toKernelEnv.replay fresh
  IO.println s!"Kernel replay passed for {fresh.size} distinct constants from {mods.size} modules."
