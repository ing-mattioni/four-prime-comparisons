import Std

/-!
Signed-trace certificate for Section 3, checked with Lean 4.24.0 and Std.

The minors are evaluated by Laplace expansion over the integers.  Separate
weighted sums of squares give the required inequalities in every linearly
ordered commutative ring, without invoking a matrix positivity criterion.
We clear denominators by working with 256 times the polynomial P.
-/

namespace Hecke.Trace
open Std Lean.Grind
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def Q (R : Type) [CommRing R] : List (List R) :=
  [[2548,-217,-3051,-74,-1286,719],
   [-217,1336,235,-463,-1094,-52],
   [-3051,235,3800,181,1063,-908],
   [-74,-463,181,218,178,-51],
   [-1286,-1094,1063,178,3464,-211],
   [719,-52,-908,-51,-211,218]]

def B (R : Type) [CommRing R] : List (List R) :=
  [[925,-317,-906],[-317,110,311],[-906,311,888]]

def J (R : Type) [CommRing R] : List (List R) :=
  [[48,-217,102],[-217,984,-463],[102,-463,218]]

def det : Nat → List (List Int) → Int
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, r::rows =>
    (r.zipIdx.map fun (c,j) =>
      (-1 : Int)^j * c * det n (rows.map (fun v => v.eraseIdx j))).sum

def leading (m : List (List Int)) : List Int :=
  (List.range m.length).map fun i =>
    det (i+1) ((m.take (i+1)).map fun r => r.take (i+1))

theorem minorsQ : leading (Q Int) =
    [2548,3357039,490915454,469099532,784512986,7763796] := by decide +kernel

theorem minorsB : leading (B Int) = [925,1261,527] := by decide +kernel

theorem minorsJ : leading (J Int) = [48,143,10] := by decide +kernel

def symmetric (m : List (List Int)) : Bool :=
  let ids := List.range m.length
  m.all (fun r => r.length == m.length) &&
    ids.all fun i => ids.all fun j => m[i]![j]! == m[j]![i]!

theorem symmetry : symmetric (Q Int) ∧ symmetric (B Int) ∧ symmetric (J Int) :=
  by decide +kernel

theorem positiveMinors :
    (leading (Q Int) ++ leading (B Int) ++ leading (J Int)).all (· > 0) = true := by
  rw [minorsQ, minorsB, minorsJ]
  decide +kernel

variable {R : Type} [CommRing R]

def dot : List R → List R → R
  | a::r, b::s => a*b + dot r s
  | _, _ => 0

def quad (m : List (List R)) (z : List R) : R :=
  dot z (m.map fun r => dot r z)

theorem squaresQ (a b c d e f : R) :
    48075934111115249729199144739404 * quad (Q R) [a,b,c,d,e,f] =
    18868106009071919045996524623*(2548*a - 217*b - 3051*c - 74*d - 1286*e + 719*f)^2 +
    275402577820669951482193*(479577*b - 9041*c - 170826*d - 438082*e + 3361*f)^2 +
    29171894936260934*(490915454*c + 280461744*d - 1677034847*e - 157405957*f)^2 +
    3340227216596088*(117274883*d - 324692356*e - 5162274*f)^2 +
    522543663954858*(392256493*e + 6408289*f)^2 +
    475775100742743003347247846744*(f)^2 := by
  simp only [quad, Q, List.map_cons, List.map_nil, dot]
  grind

theorem squaresB (a b c : R) :
    1166425 * quad (B R) [a,b,c] =
    1261*(925*a - 317*b - 906*c)^2 +
    1*(1261*b + 473*c)^2 +
    487475*(c)^2 := by
  simp only [quad, B, List.map_cons, List.map_nil, dot]
  grind

theorem squaresJ (a b c : R) :
    6864 * quad (J R) [a,b,c] =
    143*(48*a - 217*b + 102*c)^2 +
    1*(143*b - 90*c)^2 +
    480*(c)^2 := by
  simp only [quad, J, List.map_cons, List.map_nil, dot]
  grind

/-- Original matrix expression in u and v. -/
def P (u v : R) : R :=
  quad (Q R) [1,u,v,u^2,u*v,v^2] + u*v * quad (B R) [1,u,v]

/-- At x and y we use a vector scaled by 16 for Q, and by 4 for B. -/
def scaled (x y : R) : R :=
  let a := (x+y)^2
  let b := (x-y)^2
  quad (Q R) [16,4*a,4*b,a^2,a*b,b^2] + a*b * quad (B R) [4,a,b]

theorem clearDenominators (x y u v : R)
    (hu : (x+y)^2 = 4*u) (hv : (x-y)^2 = 4*v) :
    scaled x y = 256 * P u v := by
  unfold scaled
  rw [hu, hv]
  simp only [P, quad, Q, B, List.map_cons, List.map_nil, dot]
  grind

/-- Linear combination of moments for 32 P. A monomial x^i y^j uses m i j.
Every mixed term has both exponents at most four. -/
def linear32 (m : Nat → Nat → R) : R :=
  81536 * m 0 0 - 52288 * (m 2 0 + m 0 2) +
  10498 * (m 4 0 + m 0 4) - 2496 * (m 6 0 + m 0 6) +
  669 * (m 8 0 + m 0 8) + 81820 * m 2 2 -
  19440 * (m 4 2 + m 2 4) + 5638 * m 4 4 +
  90688 * m 1 1 - 32400 * (m 3 1 + m 1 3) + 14240 * m 3 3

theorem expansion (x y : R) :
    scaled x y = 8 * linear32 (fun i j => x^i * y^j) := by
  simp only [scaled, linear32, quad, Q, B, List.map_cons, List.map_nil, dot]
  grind

theorem diagonal (x : R) :
    scaled x x = 256 * (2500 + quad (J R) [1,x^2,x^4]) := by
  simp only [scaled, quad, Q, B, J, List.map_cons, List.map_nil, dot]
  grind

/-- Single-variable moments. Values not used in linear32 are immaterial. -/
def mu (R : Type) [CommRing R] : Nat → R
  | 0 | 2 => 1
  | 4 => 2
  | 6 => 5
  | 8 => 14
  | _ => 0

def table (R : Type) [CommRing R] (i j : Nat) : R := mu R i * mu R j

theorem momentValue (R : Type) [CommRing R] :
    linear32 (table R) = (8 * 4917 : R) := by
  simp only [linear32, table, mu]
  grind

/-- Only the pure even moments up to degree eight and the mixed moments of
even total degree with exponents at most four are used. -/
def needed (i j : Nat) : Prop :=
  (i+j)%2 = 0 ∧ ((i ≤ 4 ∧ j ≤ 4) ∨ (i = 0 ∧ j ≤ 8) ∨ (i ≤ 8 ∧ j = 0))

theorem requiredMoments (m : Nat → Nat → R)
    (h : ∀ i j, needed i j → m i j = table R i j) :
    linear32 m = 8 * 4917 := by
  rw [← momentValue R]
  simp (disch := unfold needed; decide) only [linear32, h]

variable {Ω : Type}

structure PositiveMean (Ω R : Type) [CommRing R] [LE R] where
  eval : (Ω → R) → R
  add (f g : Ω → R) : eval (fun t => f t + g t) = eval f + eval g
  sub (f g : Ω → R) : eval (fun t => f t - g t) = eval f - eval g
  scale (c : R) (f : Ω → R) : eval (fun t => c * f t) = c * eval f
  mono {f g : Ω → R} : (∀ t, f t ≤ g t) → eval f ≤ eval g

theorem pushMean [LE R] (E : PositiveMean Ω R) (x y : Ω → R) :
    E.eval (fun t => scaled (x t) (y t)) =
      8 * linear32 (fun i j => E.eval (fun t => (x t)^i * (y t)^j)) := by
  simp only [expansion, linear32, E.scale, E.add, E.sub]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem nonnegQ (a b c d e f : R) :
    0 ≤ quad (Q R) [a,b,c,d,e,f] := by
  have h := squaresQ a b c d e f
  have h0 := OrderedRing.sq_nonneg (a := 2548*a - 217*b - 3051*c - 74*d - 1286*e + 719*f)
  have h1 := OrderedRing.sq_nonneg (a := 479577*b - 9041*c - 170826*d - 438082*e + 3361*f)
  have h2 := OrderedRing.sq_nonneg (a := 490915454*c + 280461744*d - 1677034847*e - 157405957*f)
  have h3 := OrderedRing.sq_nonneg (a := 117274883*d - 324692356*e - 5162274*f)
  have h4 := OrderedRing.sq_nonneg (a := 392256493*e + 6408289*f)
  have h5 := OrderedRing.sq_nonneg (a := f)
  grind

theorem nonnegB (a b c : R) :
    0 ≤ quad (B R) [a,b,c] := by
  have h := squaresB a b c
  have h0 := OrderedRing.sq_nonneg (a := 925*a - 317*b - 906*c)
  have h1 := OrderedRing.sq_nonneg (a := 1261*b + 473*c)
  have h2 := OrderedRing.sq_nonneg (a := c)
  grind

theorem nonnegJ (a b c : R) :
    0 ≤ quad (J R) [a,b,c] := by
  have h := squaresJ a b c
  have h0 := OrderedRing.sq_nonneg (a := 48*a - 217*b + 102*c)
  have h1 := OrderedRing.sq_nonneg (a := 143*b - 90*c)
  have h2 := OrderedRing.sq_nonneg (a := c)
  grind

theorem nonnegative (x y : R) : 0 ≤ scaled x y := by
  let a := (x+y)^2
  let b := (x-y)^2
  have ha : 0 ≤ a := OrderedRing.sq_nonneg
  have hb : 0 ≤ b := OrderedRing.sq_nonneg
  have hQ := nonnegQ 16 (4*a) (4*b) (a^2) (a*b) (b^2)
  have hB := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb) (nonnegB 4 a b)
  unfold scaled
  grind

theorem onDiagonal (x : R) : 256 * 2500 ≤ scaled x x := by
  rw [diagonal]
  have h := nonnegJ (1 : R) (x^2) (x^4)
  grind

variable [DecidableEq R]

def indicator (x y : R) : R := if x = y then 1 else 0

theorem majorant (x y : R) :
    256 * 2500 * indicator x y ≤ scaled x y := by
  by_cases h : x = y
  · subst y
    simpa [indicator, Semiring.mul_one] using onDiagonal x
  · simpa [indicator, h, Semiring.mul_zero] using nonnegative x y

theorem originalMajorant (x y u v : R)
    (hu : (x+y)^2 = 4*u) (hv : (x-y)^2 = 4*v) :
    2500 * indicator x y ≤ P u v := by
  have p := majorant x y
  rw [clearDenominators x y u v hu hv] at p
  grind

/-- This inequality applies before taking limits, with the actual moments
of any finite sample and no assumption on their values. -/
theorem empiricalBound (E : PositiveMean Ω R) (x y : Ω → R) :
    80000 * E.eval (fun t => indicator (x t) (y t)) ≤
      linear32 (fun i j => E.eval (fun t => (x t)^i * (y t)^j)) := by
  have p := E.mono (f := fun t => 256 * 2500 * indicator (x t) (y t))
     (g := fun t => scaled (x t) (y t)) (fun t => majorant (x t) (y t))
  rw [E.scale, pushMean] at p
  grind

/-- Exact-moment form of the density calculation. The analytic passage to
prime averages and their limiting moments is external to this theorem. -/
theorem agreementBound (E : PositiveMean Ω R) (x y : Ω → R)
    (h : ∀ i j, needed i j →
       E.eval (fun t => (x t)^i * (y t)^j) = table R i j) :
    10000 * E.eval (fun t => indicator (x t) (y t)) ≤ 4917 := by
  have p := empiricalBound E x y
  rw [requiredMoments _ h] at p
  grind

end Hecke.Trace

#print axioms Hecke.Trace.minorsQ
#print axioms Hecke.Trace.minorsB
#print axioms Hecke.Trace.minorsJ
#print axioms Hecke.Trace.symmetry
#print axioms Hecke.Trace.positiveMinors
#print axioms Hecke.Trace.squaresQ
#print axioms Hecke.Trace.squaresB
#print axioms Hecke.Trace.squaresJ
#print axioms Hecke.Trace.clearDenominators
#print axioms Hecke.Trace.expansion
#print axioms Hecke.Trace.diagonal
#print axioms Hecke.Trace.momentValue
#print axioms Hecke.Trace.requiredMoments
#print axioms Hecke.Trace.pushMean
#print axioms Hecke.Trace.nonnegQ
#print axioms Hecke.Trace.nonnegB
#print axioms Hecke.Trace.nonnegJ
#print axioms Hecke.Trace.nonnegative
#print axioms Hecke.Trace.onDiagonal
#print axioms Hecke.Trace.majorant
#print axioms Hecke.Trace.originalMajorant
#print axioms Hecke.Trace.empiricalBound
#print axioms Hecke.Trace.agreementBound
