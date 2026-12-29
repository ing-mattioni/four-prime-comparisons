module
public import Level23.Profile

/-! Fricke symmetry of the scaled eta product. The log formula on the
positive imaginary axis fixes the branch of the square root. -/

@[expose] public section

open Complex hiding eta
open ModularForm

namespace Level23

private theorem sqrt_imaginary {x : ℝ} (hx : 0 < x) :
    Complex.sqrt (I * x) = Complex.sqrt I * Real.sqrt x := by
  rw [sqrt_eq_exp (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne')),
    sqrt_eq_exp I_ne_zero, log_mul_ofReal x hx I I_ne_zero, add_div, Complex.exp_add,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ofReal_exp, ofReal_mul, ofReal_div,
    ofReal_one, ofReal_ofNat]
  ring_nf

/-- On the imaginary axis the eta inversion multiplier is the positive real square root. -/
theorem eta_imaginary_inv (x : ℝ) (hx : 0 < x) :
    eta (I * ↑(x⁻¹)) = ↑(Real.sqrt x) * eta (I * ↑x) := by
  have h : I * (x : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (I * (x : ℂ)).im
    simpa using hx
  have he := eta_comp_eq_csqrt_I_inv h
  change eta (-1 / (I * (x : ℂ))) =
    (Complex.sqrt I)⁻¹ * (Complex.sqrt (I * x) * eta (I * x)) at he
  rw [show -1 / (I * (x : ℂ)) = I * ↑(x⁻¹) by
        rw [div_eq_mul_inv, mul_inv, Complex.inv_I, ofReal_inv]; ring,
    sqrt_imaginary hx, mul_assoc (Complex.sqrt I),
    inv_mul_cancel_left₀ (by rw [sqrt_eq_exp I_ne_zero]; exact Complex.exp_ne_zero _)] at he
  exact he

private theorem profile_vertical (t : ℝ) :
    profile t = eta (I * ↑(t / Real.sqrt 23)) * eta (I * ↑(t * Real.sqrt 23)) := by
  have h : 23 * (t / Real.sqrt 23) = t * Real.sqrt 23 := by
    have hs : Real.sqrt 23 ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num), mul_comm]
  unfold profile
  rw [← h, ofReal_mul, ofReal_ofNat, mul_left_comm (23 : ℂ)]

/-- The transformation exchanges the two eta factors. Their product has
weight one and sign +1 with this normalization of the imaginary axis. -/
theorem profile_inv (t : ℝ) (ht : 0 < t) :
    profile (1 / t) = (t : ℂ) * profile t := by
  have hs : 0 < Real.sqrt 23 := by positivity
  have h₁ : 1 / t / Real.sqrt 23 = (t * Real.sqrt 23)⁻¹ := by
    rw [div_div, one_div]
  have h₂ : 1 / t * Real.sqrt 23 = (t / Real.sqrt 23)⁻¹ := by
    rw [one_div, inv_div, mul_comm, div_eq_mul_inv]
  have hsqrt : Real.sqrt (t * Real.sqrt 23) * Real.sqrt (t / Real.sqrt 23) = t := by
    rw [← Real.sqrt_mul (by positivity), show t * Real.sqrt 23 * (t / Real.sqrt 23) = t^2 by
      field_simp, Real.sqrt_sq ht.le]
  rw [profile_vertical, profile_vertical, h₁, h₂, eta_imaginary_inv _ (by positivity),
    eta_imaginary_inv _ (by positivity), mul_mul_mul_comm, ← ofReal_mul, hsqrt,
    mul_comm (eta _)]

end Level23
