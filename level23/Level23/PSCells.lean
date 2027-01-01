module
public import Level23.PSBorel
public import Level23.PlaceCompact

/-! Borel cells modulo the local level and the normalized character on their stabilizer. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSCells (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

theorem small23 : ‖(23 : localRing place23)‖ < 1 := by
  rw [show (23 : localRing place23) = (prime place23 : localRing place23) by
        exact_mod_cast prime23.symm]
  exact Padic.norm_p_lt_one

theorem level_diag {b : Mat v} (h : b 1 0 = 0) (k : b ∈ levelP v) (i : Fin 2) :
    ‖b i i‖ = 1 := by
  obtain ⟨hb,hc⟩ := (levelP_iff v b).mp k
  refine le_antisymm (hb.1 i i) ?_
  have he := tri_diag h (tri_inv h) i
  rw [mul_inv_cancel,show (1 : Mat v) i i = 1 by simp] at he
  calc
    1 = ‖b i i * b⁻¹ i i‖ := by rw [← he,norm_one]
    _ ≤ ‖b i i‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hc.1 i i)

theorem Param.factor_level (P : Param v) {b : Mat v}
    (h : b 1 0 = 0) (k : b ∈ levelP v) : P.factor b = 1 := by
  have ha := level_diag h k 0
  have hd := level_diag h k 1
  have hs : P.second (Units.mk0 _ (diag_ne h).2) = 1 := by
    by_cases hv : v = place23
    · subst v
      exact P.second_small _ (((levelP_iff _ _).mp k).1.2.2.trans_lt small23)
    exact P.second_unit hv _ hd
  rw [factor,evalChar,evalChar,dite_eq_left (diag_ne h).1,dite_eq_left (diag_ne h).2,
    P.first_unit _ ha,hs,ha,hd]
  simp

theorem lower_cell (g : Mat v) (h : ‖g 1 0‖ < ‖g 1 1‖) :
    ∃ (b k : Mat v), b 1 0 = 0 ∧ k ∈ levelP v ∧ g = b*k := by
  have hd := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  let x := g 1 0 / g 1 1
  have hx : ‖x‖ < 1 := by
    rw [show x = g 1 0 / g 1 1 from rfl,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hd)).mpr h
  refine ⟨g * (lower x)⁻¹,lower x,?_,lower_levelP x hx,(inv_mul_cancel_right _ _).symm⟩
  rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
  simp [lower,x,mul_div_cancel₀ _ hd]

theorem upper_cell (g : Mat v) (h : ‖g 1 1‖ ≤ ‖g 1 0‖) :
    ∃ (b k : Mat v), b 1 0 = 0 ∧ k ∈ levelP v ∧ g = b * weylP v * k := by
  have hc : g 1 0 ≠ 0 := by
    intro hz
    exact (diag_ne hz).2 (norm_le_zero_iff.mp (by simpa [hz] using h))
  let x := g 1 1 / g 1 0
  have hx : ‖x‖ ≤ 1 := by
    unfold x
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hc)).mpr h
  refine ⟨g * (upper x)⁻¹ * weylP v,upper x,?_,upper_levelP x hx,?_⟩
  · rw [weylP_right,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simp [upper,x,mul_div_cancel₀ _ hc]
  rw [mul_assoc _ (weylP v) (weylP v),weylP_mul_self,mul_one,inv_mul_cancel_right]

theorem weyl_good (hv : v ≠ place23) : weylP v ∈ levelP v := by
  apply (levelP_away hv _).mpr
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [weylP]

end
end Level23.Adelic.Principal
