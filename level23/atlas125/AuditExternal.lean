import Lean
import TraceFamily

/-! Reject any dependency outside Lean's standard axiom set. Check the
actual constants loaded from each listed research module, including helpers. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mods := (← IO.FS.lines "external.txt").map String.toName
  let mut total := 0
  for mod in mods do
    let some idx := env.getModuleIdx? mod | throwError "module missing: {mod}"
    let mut count := 0
    for ci in env.header.moduleData[idx.toNat]!.constants do
      if ci.isUnsafe || ci.isPartial then throwError "unsafe declaration: {ci.name}"
      if !(ci.isTheorem || ci.isDefinition || (ci matches .opaqueInfo _)) then continue
      let ax ← collectAxioms ci.name
      for n in ax do
        unless allowed.contains n do throwError "unexpected axiom in {ci.name}: {n}"
      if ci.name.isInternal || isPrivateName ci.name then continue
      count := count + 1
      IO.println s!"{mod} {ci.name} {ax.toList.mergeSort Name.lt}"
    if count == 0 then throwError "no declarations: {mod}"
    total := total + count
  IO.println s!"Verified {total} named declarations in {mods.size} modules."
#print axioms Level23.Artin.CubicFamily.universal123
#print axioms Level23.Artin.CubicFamily.finite_set123
#print axioms Level23.Artin.CubicFamily.tate124
#print axioms Level23.Artin.CubicFamily.graded125
#print axioms Level23.Artin.CubicFamily.projective125
#print axioms Level23.Artin.CubicFamily.zeta125
#print axioms Level23.Artin.CubicFamily.product125
#print axioms Level23.Artin.CubicFamily.poles125
#print axioms Level23.Artin.CubicFamily.double_poles125
#print axioms Level23.Artin.CubicFamily.all_places125
#print axioms Level23.Artin.CubicFamily.point_determinant125
#print axioms Level23.Artin.CubicFamily.pure125
#print axioms Level23.Artin.CubicFamily.point_trace125
