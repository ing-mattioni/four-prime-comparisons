import Isolated.Basic

/-!
# Mixed symmetric powers on the diagonal

The product of two determinant-one symmetric traces decomposes with
multiplicity one. Checking the first three degrees of this decomposition
already forces the two possibilities in the middle case of Theorem 1.2.
-/

namespace Isolated

private theorem next_trace (x : ℝ) (i : ℕ) :
    p x (i+2) = x * p x (i+1) - p x i := by rw [p]

/-- Remove the highest degree in the tensor product. -/
theorem mixed_step (x : ℝ) (i j : ℕ) :
    p x (i+1) * p x (j+1) = p x i * p x j + p x (i+1+(j+1)) := by
  induction i generalizing j with
  | zero =>
    rw [show 0+1+(j+1) = j+2 by omega, next_trace, p, p]
    ring
  | succ i ih =>
    have h := ih (j+1)
    rw [next_trace x j, show i+1+(j+1+1) = i+1+1+(j+1) by omega] at h
    rw [next_trace x i]
    linear_combination h

/-- Clebsch–Gordan trace identity for arbitrary nonnegative indices. -/
theorem mixed_sum (x : ℝ) (i j : ℕ) :
    p x i * p x j = ∑ k ∈ Finset.range (min i j + 1), p x (i+j-2*k) := by
  induction i generalizing j with
  | zero => simp [p]
  | succ i ih =>
    cases j with
    | zero => simp [p]
    | succ j =>
      rw [mixed_step, Finset.sum_range_succ', ih,
        show min (i+1) (j+1) = min i j + 1 by omega, mul_zero, Nat.sub_zero]
      refine congrArg (· + p x (i+1+(j+1))) (Finset.sum_congr rfl ?_)
      intro k _
      exact congrArg (p x) (by omega)

/-- In the four-degree case, above total degree four the only genuine
mixed products allowed by all their diagonal constituents are (1,9) and (9,1). -/
theorem mixed_allowed (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : 5 ≤ i+j) :
    (∀ k ∈ Finset.range (min i j + 1), allowed (i+j-2*k)) ↔
      ((i=1 ∧ j=9) ∨ (i=9 ∧ j=1)) := by
  simp only [Finset.mem_range, allowed]
  constructor
  · intro h
    have top := h 0 (by omega)
    have second := h 1 (by omega)
    have sum : i+j=10 := by omega
    have small : min i j < 2 := by
      by_contra hn
      have third := h 2 (by omega)
      omega
    omega
  · rintro h k hk
    omega

end Isolated
