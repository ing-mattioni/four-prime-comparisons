module
public import Level23.HeckeSeries

@[expose] public section

/-!
Multiplying by the theta half-difference embeds the weight-one calculation
into the weight-two space. Its first two coordinates determine the product.
Cancellation takes place in ℂ⟦X⟧, so no division at the cusp is needed.
-/
open UpperHalfPlane OMA.P_mo_398280_R1_H4 OMA.Mo131814 OMA.S_mo_131814

namespace Level23
noncomputable section

def heckeProduct (p : ℕ) (hp : p.Prime) : S23 :=
  productForm (TOne p hp) (TOne_slash p hp) (TOne_holo p hp)
    (fun γ ↦ ⟨0, TOne_limit p hp γ⟩)

theorem heckeProduct_coeff (p : ℕ) (hp : p.Prime) (n : ℕ) :
    fourierCoeff (heckeProduct p hp) n = conv b (Tcoeff p) n := by
  symm
  exact ModularFormClass.qExpansion_coeff_unique one_pos period23 (f := heckeProduct p hp)
    (fun z ↦ series_product (b_series z) (d := Tcoeff p) (TOne_series p hp z)) n

theorem heckeProduct_eq (p : ℕ) (hp : p.Prime) :
    heckeProduct p hp = (e p : ℂ) • square := by
  have hz : (e 0 : ℂ) = 0 := (theta_eta_coeff 0).symm.trans b_zero
  have h0 : Tcoeff p 0 = 0 := by simp [Tcoeff, hz]
  have h1 : Tcoeff p 1 = e p := by simp [Tcoeff, hp.not_dvd_one]
  apply coeff_ext
  · rw [heckeProduct_coeff, coeff_smul, square_coeff, (initial _).1, (initial b).1,
      b_zero, mul_zero, h0]
  · rw [heckeProduct_coeff, coeff_smul, square_coeff, (initial _).2, (initial b).2,
      b_zero, b_one, h1, h0, sub_zero, sub_zero, mul_one]

theorem hecke_coefficient (p : ℕ) (hp : p.Prime) (n : ℕ) :
    Tcoeff p n = (e p : ℂ) * (e n : ℂ) := by
  have hb : PowerSeries.mk b ≠ 0 := by
    intro he
    have := congrArg (PowerSeries.coeff 1) he
    simp [b_one] at this
  have he : PowerSeries.mk (Tcoeff p) = (e p : ℂ) • PowerSeries.mk b := by
    apply mul_left_cancel₀ hb
    rw [mul_smul_comm]
    apply PowerSeries.ext
    intro k
    simp only [PowerSeries.coeff_smul, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      smul_eq_mul]
    change conv b (Tcoeff p) k = (e p : ℂ) * conv b b k
    rw [← heckeProduct_coeff p hp, heckeProduct_eq, coeff_smul, square_coeff]
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul,
    theta_eta_coeff] using congrArg (PowerSeries.coeff n) he

theorem hecke_integer (p : ℕ) (hp : p.Prime) (n : ℕ) :
    e (p * n) + (if p ∣ n then chi23Val p * e (n / p) else 0) = e p * e n := by
  have h := hecke_coefficient p hp n
  unfold Tcoeff chi23 at h
  by_cases hd : p ∣ n <;> simp only [hd, ↓reduceIte] at h ⊢ <;> exact_mod_cast h

end
end Level23
