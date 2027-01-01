import Lean
/-! Port the exported HeckeArtin dependency closure into a fresh environment.
No declaration from the export is added without kernel checking. A matching
name in Mathlib is a candidate for reuse. Every use in an imported proof term
must typecheck against the actual 4.35.0 constant. -/
open Lean
abbrev Names := Std.HashSet Name
abbrev CMap := Std.HashMap Name ConstantInfo

def target : Name := `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction
def second : Name := `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction

def renameN (fresh : Names) (n : Name) : Name :=
  if n == `Decidable.rec then `Decidable.falseTrueCases else if fresh.contains n then `HA34 ++ n else n

partial def renameE (fresh : Names) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => if n == `Decidable.rec || fresh.contains n then some (.const (renameN fresh n) us) else none
    | .proj n i x => if fresh.contains n then some (.proj (`HA34 ++ n) i (renameE fresh x)) else none
    | _ => none

-- The old Decidable recursor is represented by falseTrueCases above.
-- Replay these six definitions even when their signatures coincide.
def canShare (base : Environment) (fresh : Names) (c : ConstantInfo) : Bool := Id.run do
  let some b := base.find? c.name | return false
  if [`AddSubgroup.FG, `Subgroup.FG, `Submonoid.FG, `AddSubmonoid.FG,
      `toPrincipalIdeal,
      `MeasureTheory.Measure.integrablePower].contains c.name then return false
  let eq (x y : Expr) :=
    let z := if b.levelParams == c.levelParams then y
      else y.instantiateLevelParams b.levelParams (c.levelParams.map mkLevelParam)
    (!x.getUsedConstants.any (fun n => fresh.contains n && n != `SeminormedAddGroup.toContinuousENorm && n != `instPolynormableSpace)) && (x == z || Kernel.isDefEqGuarded base {} x z)
  if b.levelParams.length != c.levelParams.length || !eq c.type b.type then return false
  match c, b with
  | .defnInfo _, .defnInfo _ => return true
  | .thmInfo _, .thmInfo _ | .opaqueInfo _, .opaqueInfo _
  | .ctorInfo _, .ctorInfo _ | .inductInfo _, .inductInfo _
  | .recInfo _, .recInfo _ | .quotInfo _, .quotInfo _ | .axiomInfo _, .axiomInfo _ => return true
  | _, _ => return false

def computeFresh (base : Environment) (cs : CMap) (all : Array ConstantInfo) : IO Names := do
  let mut fresh : Names := {}
  let report ← IO.FS.Handle.mk "compatibility.txt" .write
  for c in all do
    if fresh.contains c.name || c.name == `Decidable || c.name == `HasFDerivAtFilter then continue
    let mut group := [c.name]
    match c with
    | .inductInfo v =>
      group := v.all ++ v.all.flatMap fun i => cs[i]!.inductiveVal!.ctors
    | .ctorInfo _ => continue
    | .recInfo v =>
      if v.all.any fresh.contains then fresh := fresh.insert c.name
      continue
    | _ => pure ()
    if !group.all (fun n => canShare base fresh cs[n]!) then
      for n in group do
        fresh := fresh.insert n
        if base.contains n then
          let deps := (cs[n]!.type.getUsedConstants ++
            ((cs[n]!.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]).filter fresh.contains
          report.putStr s!"{n} <-- {deps.toList.take 4}\n"
  report.flush
  IO.eprintln s!"Fresh {fresh.size}"
  return fresh

-- ERHCompat rederives three signatures using Mathlib 4.35.0. The kernel
-- checks each adapter *at the exported type* when it is inserted below.
def adapted (n : Name) : Bool :=
  [`MeasureTheory.Measure.prod_apply_le, `MeasureTheory.lintegral_prod_le,
    `WithZeroMulInt.toNNReal_neg_apply].contains n

-- A reference to a theorem from the host library ends the traversal.
def closure (cs : CMap) (fresh : Names) : IO Names := do
  let mut need : Names := {}
  let mut stack := [target,second]
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if need.contains n || !fresh.contains n then continue
    need := need.insert n
    let ci := cs[n]!
    stack := (if adapted n then ci.type.getUsedConstants.toList else ci.getUsedConstantsAsSet.toList) ++ stack
    if let .inductInfo v := ci then stack := v.all ++ stack
    if let .ctorInfo v := ci then stack := v.induct :: stack
  IO.eprintln s!"Required {need.size}"
  return need

def prepare (cs : CMap) (fresh : Names) (ci : ConstantInfo) :
    IO (Option Declaration) := do
  if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe/partial {ci.name}"
  let r := renameN fresh
  let e := renameE fresh
  match ci with
  | .defnInfo d => return some (.defnDecl { d with name := r d.name, all := d.all.map r, type := e d.type, value := e d.value })
  | .thmInfo d =>
    let val := if adapted d.name then mkConst (`ERHCompat ++ d.name) (d.levelParams.map mkLevelParam)
               else e d.value
    return some (.thmDecl { d with name := r d.name, all := d.all.map r, type := e d.type, value := val })
  | .opaqueInfo d => return some (.opaqueDecl { d with name := r d.name, all := d.all.map r, type := e d.type, value := e d.value })
  | .inductInfo d =>
    if d.name != d.all.head! then return none
    let types ← d.all.mapM fun n => do
      let info := (cs[n]!).inductiveVal!
      let ctors := info.ctors.map fun c => { name := r c, type := e cs[c]!.type : Constructor }
      return { name := r n, type := e info.type, ctors : InductiveType }
    return some (.inductDecl d.levelParams d.numParams types false)
  | .ctorInfo _ | .recInfo _ => return none
  | _ => throw <| IO.userError s!"not a derivation {ci.name}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `ERHCompat}] {}
  let (data, _region) ← readModuleData "full.bin"
  let cs := data.constants.foldl (init := ({} : CMap)) fun m c => m.insert c.name c
  let fresh ← computeFresh base cs data.constants
  let need ← closure cs fresh
  let mut env := base.setMainModule `HAProof
  let mut count := 0
  let mut failures := 0
  let mut blocked := 0
  for c in data.constants do
    if !need.contains c.name then continue
    let some d ← prepare cs fresh c | continue
    if !adapted c.name && c.getUsedConstantsAsSet.toList.any (fun n => need.contains n && !env.contains (renameN fresh n) &&
        !(cs[n]!.isCtor || cs[n]!.isInductive)) then
      blocked := blocked + 1
      continue
    match env.addDeclCore 0 0 d none (doCheck := true) with
    | .ok e =>
      env := e
      count := count + 1
      if count % 1000 == 0 then IO.eprintln s!"accepted {count}, failed {failures}, blocked {blocked}"
    | .error ex =>
      failures := failures + 1
      IO.eprintln s!"FAIL {c.name}"
      if failures < 120 then
        IO.eprintln ((← (ex.toMessageData {}).toString).take 1800)
  IO.eprintln s!"accepted {count}, failed {failures}, blocked {blocked}"
  unless env.contains (`HA34 ++ target) && env.contains (`HA34 ++ second) && failures == 0 && blocked == 0 do
    throw <| IO.userError "Incomplete replay"
  writeModule env "HAProof.olean"
