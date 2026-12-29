module
public import Level23.Profile

/-! Termwise integration in the full half-plane of absolute convergence.
The choice of scale absorbs the level in the completed L-function. -/

@[expose] public section

open Complex
namespace Level23
noncomputable section

private abbrev scale : ℝ := Real.sqrt 23 / (2 * Real.pi)

private lemma scale_pos : 0 < scale := by unfold scale; positivity

private lemma e_zero : e 0 = 0 := by
  rw [← fromRoots_eq]
  simp [fromRoots]

/-- The Fourier expansion on the rescaled imaginary axis. -/
theorem profile_series (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (e n : ℂ) * ↑(Real.exp (-(n / (Real.sqrt 23 / (2 * Real.pi))) * t)))
      (profile t) := by
  let z : UpperHalfPlane := ⟨I * ↑(t / Real.sqrt 23), by simp; positivity⟩
  suffices h : ∀ n : ℕ, Function.Periodic.qParam 1 (z : ℂ) ^ n =
      ↑(Real.exp (-(n / scale) * t)) by
    simpa only [smul_eq_mul, h, profile, z, UpperHalfPlane.coe_mk] using eta_series z
  intro n
  rw [Function.Periodic.qParam, ← exp_nat_mul, ofReal_exp]
  congr 1
  simp only [z, scale, ofReal_div, ofReal_mul,
    ofReal_ofNat, ofReal_neg, ofReal_natCast, ofReal_one, div_one]
  rw [div_div_eq_mul_div]
  ring_nf
  rw [I_sq]
  ring

private lemma scaled_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖(e n : ℂ)‖ / ((n : ℝ) / scale) ^ s.re) := by
  have hh := eta_LSeriesSummable hs
  rw [LSeriesSummable, ← summable_norm_iff] at hh
  convert! hh.mul_left (scale ^ s.re) using 1
  ext n
  rw [LSeries.norm_term_eq, Real.div_rpow (Nat.cast_nonneg _) scale_pos.le]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [e_zero]
  · rw [ite_eq_right hn, div_div_eq_mul_div]
    ring

/-- On Re(s) > 1, the Mellin transform is the completed Dirichlet series.
The reciprocal scale is positive, fixing the branch of the complex power. -/
theorem profile_mellin_eq {s : ℂ} (hs : 1 < s.re) :
    mellin profile s = ((↑(Real.sqrt 23) / (2 * ↑Real.pi) : ℂ) ^ s) *
      Complex.Gamma s * LSeries (fun n ↦ (e n : ℂ)) s := by
  have hpos : 0 < s.re := lt_trans zero_lt_one hs
  have hne : s ≠ 0 := fun h ↦ (by simp [h] at hpos)
  have hp (n : ℕ) : (e n : ℂ) = 0 ∨ 0 < (n : ℝ) / scale := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [e_zero]
    · exact Or.inr (div_pos (by positivity) scale_pos)
  have h := hasSum_mellin hp hpos profile_series (scaled_summable hs)
  rw [← h.tsum_eq, LSeries, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero' hne, ofReal_div,
    div_cpow_ofReal_nonneg (Nat.cast_nonneg n) scale_pos.le, ofReal_natCast,
    div_div_eq_mul_div]
  simp only [scale, ofReal_div, ofReal_mul, ofReal_ofNat]
  ring

end
end Level23
