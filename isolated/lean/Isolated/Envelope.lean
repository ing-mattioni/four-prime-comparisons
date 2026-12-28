import Isolated.Power
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# An asymmetric bound for even symmetric traces on the tempered interval

When n = 2k + 1 ≥ 7 the sine kernel is nonnegative on its first arc.
Beyond that arc the chord from zero to π/6 gives n sin θ ≥ 3.
-/
namespace Isolated
open Real Polynomial

private theorem chord (n : ℝ) (hn : 6 ≤ n) : 3/n ≤ sin (π/n) := by
  have hn0 : 0 < n := by linarith
  have hs : 6/n ≤ 1 := (div_le_iff₀ hn0).mpr (by linarith)
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show π/6 ∈ Set.Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩)
    (sub_nonneg.mpr hs) (show 0 ≤ 6/n by positivity) (sub_add_cancel _ _)
  simp only [smul_eq_mul, sin_zero, sin_pi_div_six, mul_zero, zero_add] at hc
  rwa [show 6/n * (1/2) = 3/n by ring, show 6/n * (π/6) = π/n by ring] at hc

private theorem kernel_lower (n θ : ℝ) (hn : 6 ≤ n) (hθ : 0 < θ) (ht : θ ≤ π/2) :
    (-n/3)*sin θ ≤ sin (n*θ) := by
  have hn0 : 0 < n := by linarith
  rcases le_total (n*θ) π with h|h
  · have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le).trans
      (sin_nonneg_of_nonneg_of_le_pi (by positivity) h)
  · have hi : π/n ≤ θ := (div_le_iff₀ hn0).mpr (by rwa [mul_comm])
    have hpos : 0 < π/n := by positivity
    have hlo := (chord n hn).trans
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ht hi)
    have hmul := (div_le_iff₀ hn0).mp hlo
    linarith [neg_one_le_sin (n*θ)]

theorem sine_formula (n : ℕ) (θ : ℝ) :
    p (2*cos θ) n * sin θ = sin (((n:ℝ)+1)*θ) := by
  have hs (m : ℕ) : (Chebyshev.S ℝ (m:ℤ)).eval (2*cos θ) = p (2*cos θ) m := by
    induction m using Nat.twoStepInduction with
    | zero => simp [p]
    | one => simp [p]
    | more m h h' =>
      push_cast at h' ⊢
      rw [Chebyshev.S_add_two, eval_sub, eval_mul, eval_X, h', h, p]
  rw [← hs, Chebyshev.S_two_mul_real_cos, Int.cast_natCast]

private theorem lower_nonneg_trace (k : ℕ) (u : ℝ) (hu : 0 ≤ u) (ht : u ≤ 2) :
    -(2*(k:ℝ)+1)/3 ≤ p u (2*k) := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [p_two]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  by_cases hk : k ≤ 2
  · interval_cases k <;> norm_num [p] <;> nlinarith [sq_nonneg (u^2-3/2)]
  let θ := arccos (u/2)
  have hθ : 0 < θ := arccos_pos.mpr (by linarith)
  have htθ : θ ≤ π/2 := arccos_le_pi_div_two.mpr (by linarith)
  have hc : 2*cos θ = u := by
    unfold θ
    rw [cos_arccos (by linarith) (by linarith)]
    ring
  have hn : 6 ≤ 2*(k:ℝ)+1 := by exact_mod_cast (show 6 ≤ 2*k+1 by omega)
  have hp := sine_formula (2*k) θ
  rw [hc] at hp
  push_cast at hp
  apply (mul_le_mul_iff_left₀ (sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos]))).mp
  rw [hp]
  exact kernel_lower _ _ hn hθ htθ

/-- Uniform two-sided bounds including both endpoints. -/
theorem even_trace_bounds (k : ℕ) (u : ℝ) (hu : u^2 ≤ 4) :
    -(2*(k:ℝ)+1)/3 ≤ p u (2*k) ∧ p u (2*k) ≤ 2*(k:ℝ)+1 := by
  constructor
  · rcases le_total 0 u with h|h
    · exact lower_nonneg_trace k u h (by nlinarith)
    · have h' := lower_nonneg_trace k (-u) (by linarith) (by nlinarith)
      simpa [p_sign] using h'
  · induction k with
    | zero => norm_num [p]
    | succ k ih =>
      have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sq_nonneg (p u k))
      rw [← c_even] at h
      rw [Nat.mul_succ, p_step]
      push_cast
      linarith

end Isolated
