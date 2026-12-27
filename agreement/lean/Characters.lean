import Std

/-!
Finite character calculations for §9, checked by kernel reduction.

The nine simultaneous trace pairs and their class sizes are inputs from the
binary icosahedral character table. These statements check the supplied data.
They do not construct the group or any automorphic lift.
-/

namespace Icosahedral

/-- Coordinates of a + bφ, with φ² = 1 + φ. -/
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq

instance (n : Nat) : OfNat ZPhi n := ⟨⟨Int.ofNat n, 0⟩⟩
instance : Add ZPhi := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg ZPhi := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub ZPhi := ⟨fun x y => x + (-y)⟩
instance : Mul ZPhi := ⟨fun x y =>
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

def φ : ZPhi := ⟨0, 1⟩

structure Column where
  x : ZPhi
  y : ZPhi
  size : Nat

def classes : List Column :=
  [⟨2, 2, 1⟩, ⟨-2, -2, 1⟩, ⟨0, 0, 30⟩, ⟨1, 1, 20⟩, ⟨-1, -1, 20⟩,
   ⟨φ, 1 - φ, 12⟩, ⟨-φ, φ - 1, 12⟩, ⟨1 - φ, φ, 12⟩, ⟨φ - 1, -φ, 12⟩]

/-- Symmetric power characters for determinant one. -/
def sym (x : ZPhi) : Nat → ZPhi
  | 0 => 1
  | 1 => x
  | n + 2 => x * sym x (n + 1) - sym x n

/-- Rows in the order of the two parity blocks in §9, starting at index 0. -/
def row (i : Fin 9) (c : Column) : ZPhi :=
  match i.val with
  | 0 => 1
  | 1 => sym c.x 2
  | 2 => sym c.y 2
  | 3 => sym c.x 4
  | 4 => c.x * c.y
  | 5 => c.x
  | 6 => c.y
  | 7 => sym c.x 3
  | _ => sym c.x 5

def weighted (f : Column → ZPhi) : ZPhi :=
  classes.foldr (fun c z => (⟨Int.ofNat c.size, 0⟩ : ZPhi) * f c + z) 0

/-- All values are real, so no complex conjugation is needed. -/
def gram (i j : Fin 9) : ZPhi := weighted (fun c => row i c * row j c)

set_option maxHeartbeats 8000000 in
theorem orthogonality : ∀ i j : Fin 9, gram i j = if i = j then 120 else 0 := by
  decide +kernel

def pairs : List (ZPhi × ZPhi) := classes.map fun c => (c.x, c.y)

def mass (p : Column → Prop) [DecidablePred p] : Nat :=
  (classes.filter fun c => decide (p c)).foldr (fun c z => c.size + z) 0

theorem classData :
    pairs.length = 9 ∧ pairs.Nodup ∧ mass (fun _ => True) = 120 := by
  decide +kernel

theorem agreement :
    mass (fun c => c.x = c.y) = 72 ∧ mass (fun c => c.x ≠ c.y) = 48 := by
  decide +kernel

def sq (x : ZPhi) := x * x

def joint (t u : ZPhi) : Nat := mass fun c => sq c.x = t ∧ sq c.y = u

theorem distribution :
    joint 0 0 = 30 ∧ joint 1 1 = 40 ∧ joint 4 4 = 2 ∧
    joint (sq φ) (sq (1 - φ)) = 24 ∧ joint (sq (1 - φ)) (sq φ) = 24 := by
  decide +kernel

def pow (x : ZPhi) : Nat → ZPhi
  | 0 => 1
  | n + 1 => x * pow x n

theorem moments :
    (List.range 6).map (fun n => weighted (fun c => pow (sq c.x) n)) =
      ([1, 1, 2, 5, 14, 42] : List ZPhi).map (fun v => 120 * v) ∧
    weighted (fun c => pow (sq c.x) 3 * sq c.y) = 120 * 6 := by
  decide +kernel

theorem companionIdentities :
    ∀ c ∈ classes, sym c.x 4 = sym c.y 4 ∧ sym c.x 3 = sym c.y 3 ∧
      sym c.x 5 = c.x * sym c.y 2 ∧ sym c.x 6 = sym c.y 2 + c.x * c.y ∧
      sym c.y 5 = c.y * sym c.x 2 ∧ sym c.y 6 = sym c.x 2 + c.x * c.y ∧
      c.x * sym c.y 2 = c.y * sym c.x 2 := by
  decide +kernel

def dimensions := (List.finRange 9).map fun i => row i ⟨2, 2, 1⟩

theorem degrees :
    dimensions = [1, 3, 3, 5, 4, 2, 2, 4, 6] ∧
    (dimensions.map sq).foldr (· + ·) 0 = 120 := by
  decide +kernel

theorem parity :
    ∀ i : Fin 9, ∀ c ∈ classes, row i ⟨-c.x, -c.y, c.size⟩ =
      if i.val < 5 then row i c else -(row i c) := by
  decide +kernel

/- A state stores the joint traces at two consecutive powers. For a matrix
of determinant one, the next power trace is x times the current trace
minus the preceding trace. The finite orbit check below makes the result
valid for every exponent. -/
abbrev TracePair := ZPhi × ZPhi
abbrev State := TracePair × TracePair

def next (c : Column) (s : State) : State :=
  (s.2, (c.x * s.2.1 - s.1.1, c.y * s.2.2 - s.1.2))

def powers (c : Column) : Nat → State
  | 0 => ((2, 2), (c.x, c.y))
  | n + 1 => next c (powers c n)

/-- Candidate invariant sets. Their closure is checked below. -/
def orbit (c : Column) : List State :=
  let bound := match c.size with
    | 1 => 2
    | 30 => 4
    | 20 => 6
    | _ => 10
  (List.range bound).map (powers c)

/-- Direct membership decisions keep the orbit proof independent of
propositional extensionality. -/
private def checkMem {α : Type} [DecidableEq α] (x : α) :
    (l : List α) → Decidable (x ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | y :: ys =>
    if h : x = y then
      isTrue (h ▸ List.Mem.head ys)
    else
      match checkMem x ys with
      | isTrue t => isTrue (List.Mem.tail y t)
      | isFalse f => isFalse (fun m => by
          cases m with
          | head => exact h rfl
          | tail _ t => exact f t)

local instance (priority := high) {α : Type} [DecidableEq α] (x : α) (l : List α) :
    Decidable (x ∈ l) := checkMem x l

theorem orbitCertificate :
    ∀ c ∈ classes, powers c 0 ∈ orbit c ∧
      ∀ s ∈ orbit c, s.1 ∈ pairs ∧ next c s ∈ orbit c := by
  decide +kernel

theorem powerClosure (c : Column) (hc : c ∈ classes) (n : Nat) :
    (powers c n).1 ∈ pairs := by
  have cert := orbitCertificate c hc
  have h : powers c n ∈ orbit c := by
    induction n with
    | zero => exact cert.1
    | succ k ih => exact (cert.2 (powers c k) ih).2
  exact (cert.2 (powers c n) h).1

#print axioms orthogonality
#print axioms classData
#print axioms agreement
#print axioms distribution
#print axioms moments
#print axioms companionIdentities
#print axioms degrees
#print axioms parity
#print axioms orbitCertificate
#print axioms powerClosure
end Icosahedral
