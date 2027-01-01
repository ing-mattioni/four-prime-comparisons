module
public import Level23.PlaceWeyl

/-! Two disjoint compact charts for the upper triangular quotient. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Metric
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

variable {v : Place}
local instance chartFact (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

theorem chart_lower_cont (v : Place) : Continuous (lower : localRing v → G (localRing v)) := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [lower] <;> fun_prop

theorem right_chart_factor (g : G (localRing v)) (hd : g 1 1 ≠ 0) :
    ∃ b : G (localRing v), b 1 0 = 0 ∧ g = b * lower (g 1 0 / g 1 1) := by
  refine ⟨g * (lower (g 1 0 / g 1 1))⁻¹,?_,(inv_mul_cancel_right _ _).symm⟩
  simp [lower,Matrix.mul_apply,Fin.sum_univ_two]
  field_simp
  ring

theorem compact_charts (g : G (localRing v)) :
    ∃ (b : G (localRing v)) (x : localRing v), b 1 0 = 0 ∧
      ((‖x‖ ≤ 1 ∧ g = b * lower x) ∨ (‖x‖ < 1 ∧ g = b * (lower x * weylP v))) := by
  rcases le_or_gt ‖g 1 0‖ ‖g 1 1‖ with h|h
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      have hc : g 1 0 = 0 := norm_le_zero_iff.mp (by simpa [hd] using h)
      apply g.det.ne_zero
      simp [Matrix.det_fin_two,hd,hc]
    obtain ⟨b,hb,he⟩ := right_chart_factor g hd
    refine ⟨b,_,hb,Or.inl ⟨?_,he⟩⟩
    rwa [norm_div,div_le_iff₀ (norm_pos_iff.mpr hd),one_mul]
  · have hp : 0 < ‖g 1 0‖ := (norm_nonneg _).trans_lt h
    have hd : (g * weylP v) 1 1 ≠ 0 := by
      simpa [weylP,Matrix.mul_apply,Fin.sum_univ_two] using (norm_pos_iff.mp hp)
    obtain ⟨b,hb,he⟩ := right_chart_factor _ hd
    refine ⟨b,(g * weylP v) 1 0 / (g * weylP v) 1 1,hb,Or.inr ⟨?_,?_⟩⟩
    · rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr hd),one_mul]
      simpa [weylP,Matrix.mul_apply,Fin.sum_univ_two] using h
    · rw [← mul_assoc,← he,mul_assoc,weylP_mul_self,mul_one]

theorem chart_vanish (χ : G (localRing v) → ℂ) (F : G (localRing v) → ℂ)
    (ht : ∀ b : G (localRing v), b 1 0 = 0 → ∀ g, F (b*g) = χ b * F g)
    (hw : F (weylP v) = 0) (x : localRing v)
    (hx : x ≠ 0 → F (lower x⁻¹) = 0) : F (lower x * weylP v) = 0 := by
  by_cases hn : x = 0
  · subst x
    have he : lower (0 : localRing v) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lower]
    rwa [he,one_mul]
  have hd : (lower x * weylP v) 1 1 ≠ 0 := by
    simpa [lower,weylP,Matrix.mul_apply,Fin.sum_univ_two] using hn
  obtain ⟨b,hb,he⟩ := right_chart_factor _ hd
  have he' : (lower x * weylP v) 1 0 / (lower x * weylP v) 1 1 = x⁻¹ := by
    simp [lower,weylP,Matrix.mul_apply,Fin.sum_univ_two]
  rw [he'] at he
  rw [he,ht _ hb,hx hn,mul_zero]

end
end Level23.Adelic.Principal
