import Init

/-!
The finite integer certificate in Section 4.  The kernel checks the two
coefficient arrays on the full grid of 7 × 5 rectangles, including the
unbounded cells.  The analytic argument interpreting the certificate on
the real quadrant is in the manuscript.
-/
namespace Quadrant

/-- Triples (i, j, c) encode c X^i Y^j in B₀. -/
def b0 : List (Nat × Nat × Int) :=
  [(0,0,-171), (1,0,1308), (2,0,100), (3,0,-86),
   (0,1,-342), (0,2,336), (0,3,-69), (1,1,-2198),
   (2,1,712), (1,2,543), (2,2,-220)]

/-- All input monomials fit inside the degree bounds after either substitution. -/
theorem degrees :
    b0.all (fun (x,y,_) => decide (x + y ≤ 4 ∧ x ≤ 3 ∧ y ≤ 3)) = true := by
  decide +kernel

/-- Single-variable moments used in B₀. Only indices through three enter. -/
def moment : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | _ => 0

/-- Arithmetic evaluation under the product moments in Section 2. -/
theorem mean :
    b0.foldl (fun s (x,y,c) => s + c * moment x * moment y) 0 = 324 := by
  decide +kernel

/-- Pascal recursion with zero outside the triangle. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Coefficient of t^i h^j in 2400 − B₀(t+h,t) if pos, in −B₀(t,t+h) otherwise. -/
def p (pos : Bool) (i j : Nat) : Int :=
  let c₀ : Int := if pos && i == 0 && j == 0 then 2400 else 0
  b0.foldl (fun s (x,y,c) =>
    if i + j == x + y then s - c * Int.ofNat (binom (if pos then x else y) j)
    else s) c₀

abbrev Endpoint := Nat × Nat
abbrev Cell := Endpoint × Endpoint

/-- Pairs stand for numerator and denominator, with 1/0 at infinity. -/
def tBreaks : List Endpoint := [(0,1),(2,5),(3,5),(9,10),(23,20),(2,1),(11,5),(1,0)]
def hBreaks : List Endpoint := [(0,1),(13,5),(14,5),(13,4),(17,5),(1,0)]

def cells (xs : List Endpoint) : List Cell := xs.zip xs.tail

theorem entryCount :
    2 * (cells tBreaks).length * (cells hBreaks).length * 5 * 4 = 1400 := by
  decide +kernel

/-- Sum over 0 ≤ i < n. -/
def sumLt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumLt f n + f n

/-- Entry (j,i) of Mₑ, the coefficient of r^j in (a+b r)^i (c+d r)^(e−i). -/
def matrix (e : Nat) (I : Cell) (j i : Nat) : Int :=
  let ((a,c),(b,d)) := I
  sumLt (fun k =>
    if k ≤ j ∧ j-k ≤ e-i then
      Int.ofNat (binom i k * a^(i-k) * b^k *
          binom (e-i) (j-k) * c^(e-i-(j-k)) * d^(j-k))
    else 0) (i+1)

/-- (M₄(I) P) at row r, column j. -/
def left (pos : Bool) (I : Cell) (r j : Nat) : Int :=
  sumLt (fun i => matrix 4 I r i * p pos i j) 5

/-- Entry (r,s) of M₄(I) P M₃(J)ᵀ. -/
def coeff (pos : Bool) (I J : Cell) (r s : Nat) : Int :=
  sumLt (fun j => left pos I r j * matrix 3 J s j) 4

/-- Check the indices 0 through n−1. -/
def allLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allLt p n

def check (pos : Bool) : Bool :=
  (cells tBreaks).all fun I =>
    (cells hBreaks).all fun J =>
      allLt (fun r => allLt (fun s => decide (0 ≤ coeff pos I J r s)) 4) 5

set_option maxHeartbeats 10000000 in
theorem check₀ : check false = true := by decide +kernel
set_option maxHeartbeats 10000000 in
theorem check₁ : check true = true := by decide +kernel

-- Unpack the checks by induction, without extensionality lemmas.
private theorem splitAnd {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem atMember {α : Type} {p : α → Bool} {xs : List α}
    (h : xs.all p = true) (x : α) (hx : x ∈ xs) : p x = true := by
  induction hx with
  | head => exact (splitAnd h).1
  | tail _ _ ih => exact ih (splitAnd h).2

private theorem atIndex {p : Nat → Bool} {n : Nat}
    (h : allLt p n = true) (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl he => exact he.symm ▸ (splitAnd h).1
    | inr hl => exact ih (splitAnd h).2 hl

/-- Both signs, all rectangles, and all 5 × 4 entries. -/
theorem nonnegative (pos : Bool) (I J : Cell)
    (hI : I ∈ cells tBreaks) (hJ : J ∈ cells hBreaks)
    (r s : Nat) (hr : r < 5) (hs : s < 4) : 0 ≤ coeff pos I J r s := by
  have h : check pos = true := by
    cases pos
    · exact check₀
    · exact check₁
  unfold check at h
  have h₁ := atMember h I hI
  have h₂ := atMember h₁ J hJ
  have h₃ := atIndex h₂ r hr
  exact of_decide_eq_true (atIndex h₃ s hs)

#print axioms degrees
#print axioms mean
#print axioms entryCount
#print axioms check₀
#print axioms check₁
#print axioms nonnegative
end Quadrant
