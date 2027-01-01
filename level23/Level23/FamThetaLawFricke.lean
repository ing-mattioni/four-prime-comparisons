module

public import Level23.FamThetaLaw

/-!
Identity principle on vertical lines, Fricke inversion on the whole
upper half plane and invariance under the conjugates of integer translations.
-/
@[expose] public section
open Real Complex Filter Topology
open UpperHalfPlane hiding I
open scoped Manifold ModularForm MatrixGroups
namespace Level23.Artin.CubicFamily.Form
noncomputable section

/-- Holomorphic functions agreeing above one real point agree everywhere. -/
theorem eq_on_ray {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) (x : ℝ)
    (h : ∀ t : ℝ, 0 < t → F (ofComplex (↑x + I*t)) = G (ofComplex (↑x + I*t))) :
    F = G := by
  let L : ℝ → ℂ := fun t => ↑x + I*t
  have hp (t : ℝ) (ht : 0 < t) : 0 < (L t).im := by simpa [L] using ht
  have ht : Tendsto (fun t => ofComplex (L t)) (𝓝[>] (1:ℝ)) (𝓝[≠] (ofComplex (L 1))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hL : ContinuousAt L 1 := by unfold L; fun_prop
      exact ((mdifferentiableAt_ofComplex (hp 1 one_pos)).continuousAt.comp hL).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      change ofComplex (L t) ≠ ofComplex (L 1)
      rw [ofComplex_apply_of_im_pos (hp t (one_pos.trans ht)),ofComplex_apply_of_im_pos (hp 1 one_pos)]
      intro he
      have hh := congrArg UpperHalfPlane.im he
      exact ht.ne' (by simpa [L,UpperHalfPlane.im] using hh)
  apply sub_eq_zero.mp
  apply UpperHalfPlane.eq_zero_of_frequently (hF.sub hG) (τ := ofComplex (L 1))
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  exact sub_eq_zero.mpr (h t (one_pos.trans ht))

variable {N : ℝ} (f : Form N)

theorem fricke_im (hn : 0 < N) (z : ℍ) : 0 < (-1 / (↑N * (z:ℂ))).im := by
  have hz : 0 < ((N:ℂ) * z).im := by simpa using mul_pos hn z.im_pos
  simpa [neg_div] using (⟨_,hz⟩ : ℍ).im_inv_neg_coe_pos

theorem theta_fricke (hn : 0 < N) :
    ∀ z : ℍ, f.theta (ofComplex (-1 / (↑N * (z:ℂ)))) =
      -I * (↑(Real.sqrt N) * (z:ℂ)) * f.theta z := by
  let F : ℍ → ℂ := fun z => -1 / (↑N * (z:ℂ))
  have hm : MDiff F := by
    intro z
    exact mdifferentiableAt_const.div (mdifferentiableAt_const.mul z.mdifferentiable_coe)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne') z.ne_zero)
  have hl : MDiff (fun z => f.theta (ofComplex (F z))) :=
    fun z => (f.theta_holomorphic hn _).comp z
      ((mdifferentiableAt_ofComplex (fricke_im hn z)).comp z (hm z))
  have hr : MDiff (fun z : ℍ => -I * (↑(Real.sqrt N) * (z:ℂ)) * f.theta z) :=
    (mdifferentiable_const.mul (mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe)).mul
      (f.theta_holomorphic hn)
  refine fun z => congrFun (eq_on_ray hl hr 0 ?_) z
  intro t ht
  have hn' := Complex.ofReal_ne_zero.mpr hn.ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  have hz : 0 < (I*t).im := by simpa using ht
  have hw : 0 < 1 / (N*t) := by positivity
  have h : -1 / ((N:ℂ) * (I*t)) = I * ↑(1 / (N*t)) := by
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
  simp only [F,Complex.ofReal_zero,zero_add,ofComplex_apply_of_im_pos hz,h]
  rw [ofComplex_apply_of_im_pos (by simpa using hw),f.theta_vertical hw,f.theta_vertical ht,
    f.inversion hn ht]
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem theta_period {z w : ℍ} (m : ℤ) (h : (w:ℂ) = (z:ℂ) + m) :
    f.theta w = f.theta z := by
  unfold theta
  apply tsum_congr
  intro p
  rw [thetaTerm,thetaTerm,h]
  have hs := Complex.exp_int_mul_two_pi_mul_I (m * f.value p)
  rw [Int.cast_mul] at hs
  rw [show 2 * ↑π * I * ((z:ℂ) + ↑m) * ↑(f.value p) =
      2 * ↑π * I * (z:ℂ) * ↑(f.value p) + (↑m * ↑(f.value p)) * (2 * ↑π * I) by ring,
      Complex.exp_add,hs,mul_one]

theorem theta_fricke_shear (hn : 0 < N) (z w : ℍ) (t : ℤ)
    (hw : (w:ℂ) = (z:ℂ) / (↑N * (t:ℂ) * z + 1)) :
    f.theta w = (↑N * (t:ℂ) * z + 1) * f.theta z := by
  have hn' := Complex.ofReal_ne_zero.mpr hn.ne'
  have hz := z.ne_zero
  have hnz : (N:ℂ) * (t:ℂ) * z + 1 ≠ 0 := by
    intro h
    exact w.ne_zero (by rw [hw,h,div_zero])
  have he : f.theta (ofComplex (-1 / (↑N * (w:ℂ)))) =
      f.theta (ofComplex (-1 / (↑N * (z:ℂ)))) := by
    apply f.theta_period (-t)
    rw [ofComplex_apply_of_im_pos (fricke_im hn w),ofComplex_apply_of_im_pos (fricke_im hn z)]
    dsimp
    rw [hw,Int.cast_neg]
    field_simp
    ring
  rw [f.theta_fricke hn w,f.theta_fricke hn z,hw] at he
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne'
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (mul_ne_zero hs (div_ne_zero hz hnz)))
  rw [he, ← mul_assoc _ (_ + 1), mul_assoc _ _ (_ + 1), mul_assoc _ _ (_ + 1),
    div_mul_cancel₀ _ hnz]

theorem theta_shear {N : ℕ} (f : Form (N:ℝ)) (hn : 0 < N)
    (γ : SL(2,ℤ)) (t : ℤ) (ha : γ 0 0 = 1) (hb : γ 0 1 = 0)
    (hc : γ 1 0 = (N:ℤ)*t) (hd : γ 1 1 = 1) : f.theta ∣[(1:ℤ)] γ = f.theta := by
  funext z
  rw [ModularForm.slash_action_eq'_iff,hc,hd,zpow_one,Int.cast_one,Int.cast_mul,Int.cast_natCast]
  refine f.theta_fricke_shear (by exact_mod_cast hn) z (γ • z) t ?_ |>.trans ?_
  · rw [coe_specialLinearGroup_apply,ha,hb,hc,hd]
    simp
  · rw [Complex.ofReal_natCast]

end
end Level23.Artin.CubicFamily.Form
