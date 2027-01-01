module
public import Level23.LatticeSection

/-! A group admitting a finite-volume measurable lattice section is unimodular. -/
@[expose] public section
open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped ENNReal Pointwise
namespace Level23.Lattice
noncomputable section

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H]
  {Γ : Subgroup H} [Countable Γ] {D : Set H} (μ : Measure H) [μ.IsHaarMeasure]

omit [TopologicalSpace H] [IsTopologicalGroup H] [BorelSpace H] [SecondCountableTopology H]
  [LocallyCompactSpace H] [Countable ↥Γ] [μ.IsHaarMeasure] in
theorem Section.fd (h : Section Γ D) (hm : MeasurableSet D) :
    IsFundamentalDomain Γ D μ := IsFundamentalDomain.mk' hm.nullMeasurableSet h

omit [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [LocallyCompactSpace H] [Countable ↥Γ] in
theorem Section.translate (h : Section Γ D) (g : H) :
    Section Γ ((· * g) ⁻¹' D) := by
  intro x
  simp only [Set.mem_preimage,mul_assoc]
  exact h (x*g)

theorem Section.unimodular (h : Section Γ D) (hm : MeasurableSet D) (hf : μ D ≠ ⊤) :
    μ.IsMulRightInvariant := by
  have hd := h.fd μ hm
  have hn := hd.measure_ne_zero (NeZero.ne μ)
  constructor
  intro g
  let ν := μ.map (· * g)
  have he : ν D = μ D := by
    rw [show ν = _ from rfl, Measure.map_apply (measurable_mul_const g) hm]
    exact ((h.translate g).fd μ (hm.preimage (measurable_mul_const g))).measure_eq hd
  have hp := isMulLeftInvariant_eq_smul ν μ
  change ν = μ
  rw [hp] at he ⊢
  rw [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul] at he
  have hc : (haarScalarFactor ν μ : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hn hf).mp (by rwa [one_mul])
  rw [show haarScalarFactor ν μ = 1 by exact_mod_cast hc,one_smul]

theorem Section.translate_integral (h : Section Γ D) (hm : MeasurableSet D)
    (hf : μ D ≠ ⊤) (f : H → ℂ) (hi : ∀ γ : Γ, ∀ x : H, f ((γ : H) * x) = f x) (g : H) :
    (∫ x in D, f (x*g) ∂μ) = ∫ x in D, f x ∂μ := by
  let _ := h.unimodular μ hm hf
  let e := (Homeomorph.mulRight g⁻¹).toMeasurableEquiv
  have he := e.measurableEmbedding.setIntegral_map (μ := μ) (fun x => f (x*g)) D
  change (∫ x in D, f (x*g) ∂(μ.map (· * g⁻¹))) =
    ∫ x in (· * g⁻¹) ⁻¹' D, f (x * g⁻¹ * g) ∂μ at he
  simp only [IsMulRightInvariant.map_mul_right_eq_self,mul_assoc,inv_mul_cancel,mul_one] at he
  rw [he]
  exact ((h.translate _).fd μ (hm.preimage (measurable_mul_const _))).setIntegral_eq (h.fd μ hm) hi

end
end Level23.Lattice
