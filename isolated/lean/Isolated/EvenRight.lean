import Isolated.Arc
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# False positives immediately to the right of trace 1

For degrees congruent to 2 or 10 modulo 12, choose the first suitable
sine maximum on the side where 1 < x < √2. At this point the actual
trace exceeds 11/10, while interpolation gives a smaller value. The
discrepancy has the opposite sign at √2.
-/
namespace Isolated
open Real

private theorem right_nodes (k : ℕ) :
    p 0 (12*k+2) = -1 ∧ p 1 (12*k+2) = 0 ∧
    p 0 (12*k+10) = -1 ∧ p 1 (12*k+10) = -1 := by
  have s0 (m : ℕ) : p 0 (m+12) = p 0 m := by simp [p]
  have s1 (m : ℕ) : p 1 (m+12) = p 1 m := by simp only [p]; ring
  induction k with
  | zero => norm_num [p]
  | succ k h =>
    rw [show 12*(k+1)+2 = 12*k+2+12 by omega, show 12*(k+1)+10 = 12*k+10+12 by omega,
      s0,s1,s0 (12*k+10),s1 (12*k+10)]
    exact h

private theorem cand_right (m : ℕ) (hm : 11 ≤ m) (x : ℝ) (hx : 1 < x)
    (h : (m%12 = 2 ∧ ((m:ℝ)+1)*(x^2-1) ≤ 63/10) ∨
         (m%12 = 10 ∧ ((m:ℝ)+1)*(x^2-1) ≤ 147/10)) :
    cand x m < 11/10 := by
  have hw : 0 < x^2-1 := by nlinarith
  obtain ⟨h0,h1,h0',h1'⟩ := right_nodes (m/12)
  unfold cand interp
  rcases h with ⟨h,hb⟩|⟨h,hb⟩
  · have hn : 15 ≤ (m:ℝ)+1 := by exact_mod_cast (show 15 ≤ m+1 by omega)
    have hw' : x^2-1 ≤ 42/100 := by
      linarith [mul_le_mul_of_nonneg_right hn hw.le]
    rw [show 12*(m/12)+2 = m by omega] at h0 h1
    rw [show m%2 = 0 by omega, pow_zero, one_mul, if_pos rfl,h0,h1]
    have hu := mul_le_mul_of_nonneg_left hb (sq_nonneg x)
    linarith [sq_nonneg (x^2-1)]
  · have hn : 23 ≤ (m:ℝ)+1 := by exact_mod_cast (show 23 ≤ m+1 by omega)
    have hw' : x^2-1 ≤ 64/100 := by
      linarith [mul_le_mul_of_nonneg_right hn hw.le]
    rw [show 12*(m/12)+10 = m by omega] at h0' h1'
    rw [show m%2 = 0 by omega, pow_zero, one_mul, if_pos rfl,h0',h1']
    have huv := mul_le_mul_of_nonneg_left
      (show ((m:ℝ)+2)*(x^2-1) ≤ 147/10 + 64/100 by linarith) (sq_nonneg x)
    linarith

private theorem max_right (m : ℕ) (θ : ℝ) (hl : π/4 < θ) (hr : θ < π/3)
    (hx : 1 < 2 * cos θ) (h : sin (((m:ℝ)+1)*θ) = 1) :
    11/10 < p (2*cos θ) m := by
  have hs : 0 < sin θ :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have ht : sin θ < 9/10 := by
    nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (cos θ - 1/2), sq_nonneg (sin θ - 9/10)]
  apply (mul_lt_mul_iff_left₀ hs).mp
  rw [sine_formula, h]
  linarith

private theorem maximum_angle (m : ℕ) (hr : m%12=2 ∨ m%12=10) (hm : 11 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ((m:ℝ)+1)*(π/12) ∧
      sin (((m:ℝ)+1)*(π/3)-δ) = 1 ∧
      ((m%12 = 2 ∧ 4*δ ≤ 63/10) ∨ (m%12 = 10 ∧ 4*δ ≤ 147/10)) := by
  rcases hr with h|h
  · have hn : 15 ≤ (m:ℝ)+1 := by exact_mod_cast (show 15 ≤ m+1 by omega)
    refine ⟨π/2, by positivity, ?_, ?_, Or.inl ⟨h,by linarith [pi_lt_d2]⟩⟩
    · linarith [mul_le_mul_of_nonneg_right hn pi_pos.le,pi_pos]
    · have he : ((m:ℝ)+1)*(π/3)-π/2 = π/2 + ((2*(m/12):ℕ):ℝ)*(2*π) := by
        have hcast : (m:ℝ) = 12*((m/12:ℕ):ℝ)+2 := by exact_mod_cast (show m = 12*(m/12)+2 by omega)
        push_cast
        linear_combination π/3*hcast
      rw [he,sin_add_nat_mul_two_pi,sin_pi_div_two]
  · have hn : 23 ≤ (m:ℝ)+1 := by exact_mod_cast (show 23 ≤ m+1 by omega)
    refine ⟨7*π/6, by positivity, ?_, ?_, Or.inr ⟨h,by linarith [pi_lt_d2]⟩⟩
    · linarith [mul_le_mul_of_nonneg_right hn pi_pos.le,pi_pos]
    · have he : ((m:ℝ)+1)*(π/3)-7*π/6 = π/2 + ((2*(m/12)+1:ℕ):ℝ)*(2*π) := by
        have hcast : (m:ℝ) = 12*((m/12:ℕ):ℝ)+10 := by exact_mod_cast (show m = 12*(m/12)+10 by omega)
        push_cast
        linear_combination π/3*hcast
      rw [he,sin_add_nat_mul_two_pi,sin_pi_div_two]

/-- A single trace match may be spurious in both even progressions. -/
theorem even_right_spurious (m : ℕ) (hm : 11 ≤ m) (hr : m%12=2 ∨ m%12=10) :
    ∃ x : ℝ, hit x m ∧ ¬ admits x m := by
  obtain ⟨δ,hδ,hd,hmax,hd'⟩ := maximum_angle m hr hm
  let n : ℝ := (m:ℝ)+1
  let θ := π/3 - δ/n
  have hn : 0 < n := by unfold n; positivity
  have hθ : π/4 < θ := by
    have h : δ/n < π/12 := (div_lt_iff₀ hn).mpr (by rwa [mul_comm])
    unfold θ
    linarith
  have hθ' : θ < π/3 := sub_lt_self _ (div_pos hδ hn)
  obtain ⟨hx,ht⟩ := arc_right θ hθ hθ'
  have he : sin (n*θ) = 1 := by
    rw [show n*θ = n*(π/3) - δ by unfold θ; field_simp]
    exact hmax
  have hb : n*((2*cos θ)^2-1) ≤ 4*δ := by
    have h := (le_abs_self _).trans (arc_bound θ)
    rw [show θ-π/3 = -(δ/n) by unfold θ; ring, abs_neg, abs_of_pos (div_pos hδ hn)] at h
    calc
      _ ≤ n*(4*(δ/n)) := mul_le_mul_of_nonneg_left h hn.le
      _ = _ := by field_simp
  have hc : cand (2*cos θ) m < 11/10 := by
    apply cand_right m hm _ hx
    rcases hd' with ⟨h,h'⟩|⟨h,h'⟩
    · exact Or.inl ⟨h,hb.trans h'⟩
    · exact Or.inr ⟨h,hb.trans h'⟩
  apply right_ivt m (by omega) _ hx ht (hc.trans (max_right m θ hθ hθ' hx he))
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he' : ¬ allowed m := by unfold allowed; omega
  unfold cand
  rw [hs]
  exact lt_of_le_of_ne (four_le m _ hs (by positivity)) (mt (four m _ hs).mp he')

end Isolated
