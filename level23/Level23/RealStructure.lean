module
public import Level23.ClassicalPacket
public import Level23.ArtinCompletion

/-! Complex conjugation of the Mellin integral and the arithmetic conductor
in the real-gamma normalization. -/
@[expose] public section
open UpperHalfPlane hiding I
open Complex MeasureTheory OMA.P_mo_398280_R1_H4
open scoped ComplexConjugate Real
namespace Level23.Classical
noncomputable section

theorem profile_real {t : ℝ} (ht : 0 < t) : conj (profile t) = profile t := by
  let z : ℍ := ⟨I * ↑(t / Real.sqrt 23), by simp; positivity⟩
  have he : profile t = fFun z := (theta_eta z).symm
  have hz : -conj (z : ℂ) = (z : ℂ) := by simp [z]
  rw [he, ← fFun_reflection_ofComplex, hz, ofComplex_apply]

theorem real_mellin (s : ℂ) : conj (completedL (conj s)) = completedL s := by
  unfold completedL mellin
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have ha : (t : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg ht'.le]; exact Real.pi_ne_zero.symm
  simp only [smul_eq_mul, map_mul, profile_real ht']
  rw [show conj s - 1 = conj (s - 1) by simp, ← conj_cpow _ _ ha, conj_ofReal]

theorem functional (s : ℂ) : Artin.completed s = conj (Artin.completed (1 - conj s)) := by
  rw [Artin.completed_reflection, Artin.completed, Artin.completed, map_mul, map_ofNat, real_mellin]

theorem scale (s : ℂ) : (23 : ℂ) ^ (s / 2) = (↑(Real.sqrt 23) : ℂ) ^ s := by
  have hs : (↑(Real.sqrt 23) : ℂ) ^ 2 = 23 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 23)
  have he : log (23 : ℂ) = 2 * log (↑(Real.sqrt 23) : ℂ) := by
    calc
      _ = log (↑(Real.sqrt 23) * ↑(Real.sqrt 23) : ℂ) := by rw [← sq, hs]
      _ = _ := by
        rw [log_mul_ofReal _ (by positivity) _ (by simp), ofReal_log (by positivity)]
        ring
  rw [cpow_def_of_ne_zero (by norm_num), cpow_def_of_ne_zero (by simp), he]
  congr 1
  ring

theorem quotient {s : ℂ} (hs : 1 < s.re) :
    Artin.completed s / ((23 : ℂ) ^ (s / 2) * (Gammaℝ s * Gammaℝ (s + 1))) = etaL s := by
  rw [scale, Artin.gamma_normalization, Artin.completed, completedL_eq_series hs, etaL_eq_series hs]
  have h := Gamma_ne_zero_of_re_pos (lt_trans zero_lt_one hs)
  field_simp [levelScale_pow_ne_zero s]
  exact mul_comm _ _

end
end Level23.Classical
