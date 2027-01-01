module
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.Basic.Complex.Basic

/-! Rational points of projective space over finite extensions. The other
factor may be an arbitrary finite set with the given cardinality. -/
@[expose] public section
namespace Level23.Projective
noncomputable section

abbrev points (K : Type) [Field K] (r : ℕ) :=
  Projectivization K (Fin (r+1) → K)

theorem card_points (K : Type) [Field K] [Finite K] (r : ℕ) :
    Nat.card (points K r) = ∑ j ∈ Finset.range (r+1), (Nat.card K)^j :=
  Projectivization.card_of_finrank K (Fin (r+1) → K) (by simp)

/-- The factor on the left counts the points coming from `g` closed points
of degree `f`. We use this expression only for positive extension degrees. -/
def count (p f g r k : ℕ) : ℕ :=
  (if f ∣ k then g*f else 0) * ∑ j ∈ Finset.range (r+1), (p^k)^j

theorem card_product (A : Type) [Finite A] (K : Type) [Field K] [Finite K]
    (p f g r k : ℕ) (hK : Nat.card K = p^k)
    (hA : Nat.card A = if f ∣ k then g*f else 0) :
    Nat.card (A × points K r) = count p f g r k := by
  rw [Nat.card_prod,card_points,hK,hA,count]

/-- The expected local Euler denominator in the variable `X`. -/
def polynomial (p f g r : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range (r+1), (1 - (Polynomial.C ((p : ℂ)^j) * Polynomial.X)^f)^g

end
end Level23.Projective
