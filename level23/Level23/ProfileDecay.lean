module
public import Level23.Profile

/-! Continuity and rapid decay on the positive ray follow from the
theta–eta identity and cuspidality of the weight-one theta difference. -/

@[expose] public section

open UpperHalfPlane Filter Asymptotics MeasureTheory
open OMA.P_mo_398280_R1_H4

namespace Level23

private theorem profile_at (t : ℝ) (ht : 0 < t) :
    profile t = fCusp (ofComplex (Complex.I * ↑(t / Real.sqrt 23))) := by
  have ht' : 0 < t / Real.sqrt 23 := by positivity
  change _ = fFun _
  rw [theta_eta, ofComplex_apply_of_im_pos (by simpa using ht')]
  rfl

theorem profile_continuous : ContinuousOn profile (Set.Ioi 0) := by
  have h : ContinuousOn (fun u : ℝ ↦ fCusp (ofComplex (Complex.I * u))) (Set.Ioi 0) :=
    by fun_prop
  have hd : ContinuousOn (fun t : ℝ ↦ t / Real.sqrt 23) (Set.Ioi 0) := by fun_prop
  refine (h.comp hd ?_).congr (fun t ht ↦ profile_at t ht)
  exact fun _ ht ↦ div_pos ht (by positivity)

theorem profile_integrable : LocallyIntegrableOn profile (Set.Ioi 0) :=
  profile_continuous.locallyIntegrableOn measurableSet_Ioi

theorem profile_decay (r : ℝ) : profile =O[atTop] (fun t : ℝ ↦ t ^ r) := by
  let z := fun t : ℝ ↦ ofComplex (Complex.I * ↑(t / Real.sqrt 23))
  have hz (t : ℝ) (ht : 0 < t) : (z t).im = t / Real.sqrt 23 := by
    have ht' : 0 < t / Real.sqrt 23 := by positivity
    simp [z, ← coe_im, ofComplex_apply_of_im_pos, ht']
  have hzTop : Tendsto z atTop atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    refine ((tendsto_div_const_atTop_of_pos (by positivity : 0 < Real.sqrt 23)).mpr
      tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht using (hz t ht).symm
  let : (OMA.S_mo_398280.level 23).IsArithmetic := by
    unfold OMA.S_mo_398280.level
    infer_instance
  obtain ⟨c, hc, h⟩ := CuspFormClass.exp_decay_atImInfty' fCusp
  have hc' : 0 < c / Real.sqrt 23 := by positivity
  refine (EventuallyEq.isBigO ?_).trans ((h.comp_tendsto hzTop).trans
    ((EventuallyEq.isBigO ?_).trans (isLittleO_exp_neg_mul_rpow_atTop hc' r).isBigO))
  · filter_upwards [eventually_gt_atTop 0] with t ht using profile_at t ht
  · filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, hz t ht]
    congr 1
    ring

end Level23
