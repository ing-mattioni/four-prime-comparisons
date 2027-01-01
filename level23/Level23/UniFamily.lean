module
public import Level23.UniData
public import Level23.Satake

/-! No new hypotheses on the parameter. The classical and adelic data are
read off from the actual form and its central character. -/
@[expose] public section
open Level23.Adelic Level23.Adelic.Uniform
namespace Level23.Artin.CubicFamily
noncomputable section

open Level23.Artin.CubicInduction in
theorem finite_roots (m : Parameter) (p : ℕ) (hp : p.Prime) (hg : ¬p ∣ level m) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ r + nebentypus (disc m) p / r = (fourier m (disc m) p : ℂ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,he,_⟩ := normalized_discr m
  have hn := mt (det_zero m (disc m) p).mp hg
  rw [nebentypus_prime m he, fourier_prime _ _ hp,detTerm]
  rw [detTerm] at hn
  have h := code_le m (disc m) hp
  generalize code m (disc m) p = n at *
  interval_cases n
  · have hz := Complex.norm_eq_one_of_pow_eq_one z_primitive.pow_eq_one (by decide)
    have hne := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero : ‖z‖ ≠ 0)
    refine ⟨z,hz,?_⟩
    norm_num
    field_simp
    linear_combination z_quad
  · exact ⟨1,norm_one,by norm_num⟩
  · simp at hn
  · exact ⟨1,norm_one,by norm_num⟩

def System.datum {m : Parameter} (h : System m) : Datum where
  N := level m
  positive := level_pos m
  squarefree := Int.squarefree_natAbs.mpr (normalized_discr m).choose_spec.2
  form := h.form
  χ := nebentypus (disc m)
  ω := h.adelic.center.choose
  props := h.adelic.center.choose_spec.1
  ramified := h.adelic.center.choose_spec.2
  character := h.eigenform.weight.2
  normalized := h.eigenform.normalized
  a p := (fourier m (disc m) p : ℂ)
  hecke := h.eigenform.eigen
  bad_value p hp hd := by
    change p ∣ (disc m).natAbs at hd
    rw [fourier_prime _ _ hp,code,dite_eq_left hp,ite_eq_left hd]
    norm_num
  roots := finite_roots m

end
end Level23.Artin.CubicFamily
