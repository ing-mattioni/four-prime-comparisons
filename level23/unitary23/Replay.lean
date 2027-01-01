import Lean.CoreM
import Lean.Replay

/-!
Batch replay with the Lean 4.35.0 kernel. The input is the complete data
(including the private part) of the listed modules, as in LeanChecker.
Only their external imports are loaded into the starting environment.
Adapted from LeanChecker.lean, copyright 2023 Kim Morrison, Apache 2.0.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := (← IO.FS.lines "unitary23/modules.txt").map String.toName
  let mut base : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut shared := 0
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
        if c.isUnsafe || c.isPartial then
          throw <| IO.userError s!"unsafe or partial constant {c.name}"
        if let some prev := fresh[c.name]? then
          unless prev.type == c.type && prev.value? == c.value? && prev.levelParams == c.levelParams do
            throw <| IO.userError s!"conflict in batch {c.name}"
          shared := shared + 1
        fresh := fresh.insert c.name c
    else throw <| IO.userError s!"empty module {m}"
  let env ← importModules base {}
  for m in mods do
    if (env.getModuleIdx? m).isSome then throw <| IO.userError s!"already loaded {m}"
  let all := fresh
  for (n, c) in all do
    if let some prev := env.find? n then
      unless prev.type == c.type && prev.value? == c.value? && prev.levelParams == c.levelParams do
        throw <| IO.userError s!"conflict with external imports {n}"
      shared := shared + 1
      fresh := fresh.erase n
  discard <| env.toKernelEnv.replay fresh
  IO.println s!"Kernel replay passed for {fresh.size} distinct constants from {mods.size} modules ({shared} repeated entries with identical types and values)."
