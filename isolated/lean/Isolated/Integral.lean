import Isolated.Fusion
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Integrality from a single trace match

The affine E₈ recurrence already shows the interpolant is integral:
its value on the diagonal is a sum of integral character polynomials
of degree at most four. The discrepancy in degree m ≥ 5 is monic.
-/
noncomputable section
namespace Isolated
open Polynomial

private def symInt : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | m+2 => X * symInt (m+1) - symInt m

private theorem symInt_spec (m : ℕ) :
    (symInt m).Monic ∧ (symInt m).natDegree = m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [symInt]
  | one => simp [symInt]
  | more m hm hm1 =>
    have hd : (X * symInt (m+1)).natDegree = m+2 := by
      rw [natDegree_mul X_ne_zero hm1.1.ne_zero, natDegree_X, hm1.2]
      omega
    have hlt : (symInt m).natDegree < (X * symInt (m+1)).natDegree := by
      rw [hd, hm.2]
      omega
    rw [symInt]
    exact ⟨(monic_X.mul hm1.1).sub_of_left (degree_lt_degree hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd⟩

private theorem symInt_eval (x : ℝ) (m : ℕ) :
    aeval (x:ℂ) (symInt m) = (p x m:ℂ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [symInt,p]
  | one => simp [symInt,p]
  | more m hm hm1 => rw [symInt, map_sub, map_mul, aeval_X, hm1, hm, p]; push_cast; rfl

private def rowInt (w : Fusion.Vec) : ℤ[X] :=
  C w.v0 + C w.v1 * X + C w.v2 * (X^2-1) + C w.v3 * (X*(X^2-2)) +
  C w.v4 * (X^4-3*X^2+1) + C w.v5 * (X*(X^2-1)) + C w.v6 * (X * X) +
  C w.v7 * X + C w.v8 * (X^2-1)

private theorem rowInt_degree (w : Fusion.Vec) : (rowInt w).natDegree ≤ 4 := by
  unfold rowInt
  compute_degree!

private theorem rowInt_eval (x : ℝ) (w : Fusion.Vec) :
    aeval (x:ℂ) (rowInt w) = (Fusion.eval w x x:ℂ) := by
  simp [rowInt,Fusion.eval,map_ofNat]

/-- All diagonal matches in a fixed degree lie on one monic polynomial
whose degree is exactly that of the symmetric power. -/
theorem match_fixed_monic (m : ℕ) (hm : 5 ≤ m) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = m ∧
      ∀ x : ℝ, p x m = x^(m%2)*interp m (x^2) → aeval (x:ℂ) f = 0 := by
  obtain ⟨hs,hd⟩ := symInt_spec m
  have hlt : (rowInt (Fusion.v m)).natDegree < (symInt m).natDegree := by
    rw [hd]
    exact lt_of_le_of_lt (rowInt_degree _) hm
  refine ⟨symInt m - rowInt (Fusion.v m), hs.sub_of_left (degree_lt_degree hlt),
    (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd, ?_⟩
  intro x h
  rw [map_sub, symInt_eval, rowInt_eval, Fusion.diagonal, h, sub_self]

/-- A trace equal to the candidate is a root of a monic integral polynomial. -/
theorem match_monic (m : ℕ) (hm : 5 ≤ m) (x : ℝ)
    (h : p x m = x^(m%2)*interp m (x^2)) :
    ∃ f : ℤ[X], f.Monic ∧ aeval (x:ℂ) f = 0 := by
  obtain ⟨f,hf,_,he⟩ := match_fixed_monic m hm
  exact ⟨f,hf,he x h⟩

/-- A single match implies integrality of the squared trace. -/
theorem integral_match (m : ℕ) (hm : 5 ≤ m) (x : ℝ)
    (h : p x m = x^(m%2)*interp m (x^2)) :
    IsIntegral ℤ ((x^2:ℝ):ℂ) := by
  obtain ⟨f,hf,he⟩ := match_monic m hm x h
  have hx : IsIntegral ℤ (x:ℂ) := ⟨f,hf,he⟩
  rw [Complex.ofReal_pow]
  exact hx.pow 2

end Isolated
