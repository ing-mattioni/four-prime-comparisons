module
public import Level23.PSFixed

/-! A projective residue ball is obtained by subtracting two translates. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSCut (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

abbrev up (v : Place) := scale (uniformizer v) 1
abbrev down (v : Place) := scale 1 (uniformizer v)

theorem big_chart (g : Mat v) (h : ‖g 1 1‖ ≤ ‖g 1 0‖) :
    ∃ (b : Mat v) (t : localRing v), b 1 0 = 0 ∧ ‖t‖ ≤ 1 ∧ g = b * weylP v * upper t := by
  have hc : g 1 0 ≠ 0 := by
    intro hz
    exact (diag_ne hz).2 (norm_le_zero_iff.mp (by simpa [hz] using h))
  let t := g 1 1 / g 1 0
  refine ⟨g * (upper t)⁻¹ * weylP v,t,?_,?_,?_⟩
  · rw [weylP_right,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simp [upper,t,mul_div_cancel₀ _ hc]
  · unfold t
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hc)).mpr h
  rw [mul_assoc _ (weylP v) (weylP v),weylP_mul_self,mul_one,inv_mul_cancel_right]

namespace Param
variable (P : Param v)

theorem gap : P.factor (down v) - P.factor (up v) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have h := P.factor_sq (b := down v) (by simp [down,scale])
  rw [he,P.factor_sq (b := up v) (by simp [up,scale])] at h
  simp only [down,up,scale,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Units.val_one,norm_one,Complex.ofReal_one,div_one] at h
  have hp : ‖(uniformizer v).val‖ < 1 := Padic.norm_p_lt_one
  have hp' := norm_pos_iff.mpr (uniformizer v).ne_zero
  have hh : ‖(uniformizer v).val‖ = 1 / ‖(uniformizer v).val‖ := by exact_mod_cast h
  exact (not_lt.mpr hp.le) (hh.symm ▸ (one_lt_div hp').mpr hp)

theorem std_large (g : Mat v) (h : ‖g 1 1‖ ≤ ‖g 1 0‖) :
    P.standard (g * down v) = P.factor (up v) * P.standard g := by
  obtain ⟨b,t,hb,ht,rfl⟩ := big_chart g h
  have he : upper t * down v = down v * upper (t * (uniformizer v).val) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper,down,scale,Matrix.mul_apply,Fin.sum_univ_two]
  have hm : ‖t * (uniformizer v).val‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) Padic.norm_p_lt_one.le).trans ht
  rw [mul_assoc,he,← mul_assoc,P.standard_right _ _ (upper_levelP _ hm),
    P.standard_right _ _ (upper_levelP _ ht),mul_assoc,down,weylP_scale,
    P.standard_left b hb,P.standard_left b hb,
    P.standard_left _ (by simp [scale]),up,mul_left_comm]

end Param

end
end Level23.Adelic.Principal
