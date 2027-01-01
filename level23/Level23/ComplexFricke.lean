module
public import Level23.Identity

/-!
# Fricke involution on the whole upper half-plane

The theta expansion has real coefficients, so reflection across the imaginary
axis conjugates its value. Applying eta inversion at both z and 23z then
gives the weight-one Fricke multiplier −i. Its contribution to the sign of
the completed L-function, after the factor i from the weight, is +1.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex hiding eta
open ModularForm OMA.P_mo_398280_R1_H4
open scoped ComplexConjugate

namespace Level23

/-- Reflection in the imaginary axis conjugates the value of the form. -/
theorem fFun_reflection (z : ℍ) : fFun (J • z) = conj (fFun z) := by
  apply (b_series (J • z)).unique
  refine (Complex.hasSum_conj'.mpr (b_series z)).congr_fun fun n ↦ ?_
  have hq : conj (Function.Periodic.qParam 1 (z : ℂ)) =
      Function.Periodic.qParam 1 (↑(J • z) : ℂ) := by
    rw [coe_J_smul, Function.Periodic.qParam, Function.Periodic.qParam, ← exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I]
    ring
  simp only [smul_eq_mul, map_mul, map_pow, hq, theta_eta_coeff, map_intCast]

theorem fFun_reflection_ofComplex (z : ℍ) :
    fFun (ofComplex (-conj (z : ℂ))) = conj (fFun z) := by
  rw [← J_smul, fFun_reflection]

private theorem csqrt_sqr {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, sq, ← Complex.exp_add, add_halves, exp_log hz]

/-- Multiplication by a positive real number leaves the chosen argument intact. -/
private theorem csqrt_scale {w : ℂ} (hw : w ≠ 0) {t : ℝ} (ht : 0 < t) :
    Complex.sqrt (w * t) = Complex.sqrt w * ↑(Real.sqrt t) := by
  rw [sqrt_eq_exp (mul_ne_zero hw (ofReal_ne_zero.mpr ht.ne')),
    sqrt_eq_exp hw, log_mul_ofReal t ht w hw, add_div, Complex.exp_add,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, ofReal_exp, ofReal_mul, ofReal_div,
    ofReal_one, ofReal_ofNat]
  ring_nf

/-- Both eta factors invert, exchanging their arguments. -/
theorem fFun_fricke_direct (z : ℍ) :
    fFun (ofComplex (-1 / (23 * (z : ℂ)))) = -I * (↑(Real.sqrt 23) * (z : ℂ)) * fFun z := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hw : 0 < (23 * (z : ℂ)).im := by
    rw [show (23 : ℂ) = ↑(23 : ℝ) by norm_num, Complex.mul_im, ofReal_im, ofReal_re, zero_mul, add_zero]
    exact mul_pos (by norm_num) z.im_pos
  have hinv : 0 < (-1 / (23 * (z : ℂ))).im := by
    simpa [neg_div] using (⟨_, hw⟩ : ℍ).im_inv_neg_coe_pos
  have h₁ := eta_comp_eq_csqrt_I_inv z.2
  have h₂ := eta_comp_eq_csqrt_I_inv (show 23 * (z : ℂ) ∈ upperHalfPlaneSet from hw)
  change eta (-1 / (z : ℂ)) =
    (Complex.sqrt I)⁻¹ * (Complex.sqrt z * eta z) at h₁
  change eta (-1 / (23 * (z : ℂ))) =
    (Complex.sqrt I)⁻¹ * (Complex.sqrt (23 * (z : ℂ)) * eta (23 * (z : ℂ))) at h₂
  have hs : Complex.sqrt (23 * (z : ℂ)) = Complex.sqrt z * ↑(Real.sqrt 23) := by
    rw [mul_comm (23 : ℂ)]
    simpa using csqrt_scale hz (show (0 : ℝ) < 23 by norm_num)
  rw [theta_eta, ofComplex_apply_of_im_pos hinv, theta_eta]
  change eta (-1 / (23 * (z : ℂ))) * eta (23 * (-1 / (23 * (z : ℂ)))) = _
  rw [show 23 * (-1 / (23 * (z : ℂ))) = -1 / (z : ℂ) by field_simp, h₁, h₂, hs]
  calc
    _ = ((Complex.sqrt I)⁻¹ ^ 2) * (↑(Real.sqrt 23) * Complex.sqrt z ^ 2) *
        (eta z * eta (23 * (z : ℂ))) := by ring
    _ = _ := by rw [inv_pow, csqrt_sqr I_ne_zero, csqrt_sqr hz, Complex.inv_I]

/-- Fricke identity in the convention with the conjugated reflection. -/
theorem fFun_fricke (z : ℍ) :
    fFun (ofComplex (-1 / (23 * (z : ℂ)))) =
      -I * (↑(Real.sqrt 23) * (z : ℂ)) * conj (fFun (J • z)) := by
  rw [fFun_fricke_direct, fFun_reflection, conj_conj]

theorem fFun_fricke_ofComplex (z : ℍ) :
    fFun (ofComplex (-1 / (23 * (z : ℂ)))) =
      -I * (↑(Real.sqrt 23) * (z : ℂ)) * conj (fFun (ofComplex (-conj (z : ℂ)))) := by
  rw [← J_smul, fFun_fricke]

/-- Normalized weight-one identity with the unit multiplier −i. -/
theorem fFun_fricke_normal : ‖-I‖ = 1 ∧ ∀ z : ℍ,
    fFun (ofComplex (-1 / ((↑(23 : ℕ) : ℂ) * (z : ℂ)))) =
      -I * (↑(Real.sqrt ↑(23 : ℕ)) * (z : ℂ)) ^ (1 : ℤ) * conj (fFun (J • z)) := by
  refine ⟨by simp, fun z ↦ ?_⟩
  simpa using fFun_fricke z

/-- With holomorphic parity zero, the weight-one multiplier yields sign +1. -/
theorem fFun_fricke_sign : I ^ (1 : ℤ) * (-1 : ℂ) ^ (0 : ℕ) * -I = 1 := by
  simp

end Level23
