module
public import Level23.PSMeasure

/-! Haar change of variables on compact subsets with prescribed translates. -/
@[expose] public section
open NumberField MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Classical ENNReal ComplexConjugate
namespace Level23.Adelic.Principal
open Orbit
noncomputable section

local instance instPrimePSMeasureSwap (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩


section
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H]
  (μ : Measure H) [μ.IsHaarMeasure]

theorem swap_integral (D : Set H) (ho : IsOpen D) (hc : IsCompact D) (hn : D.Nonempty)
    (g : H) (h : ∀ x, x*g ∈ D ↔ g*x ∈ D) (f : H → ℂ) :
    (∫ x in D, f (x*g) ∂μ) = ∫ x in D, f (g*x) ∂μ := by
  let ν := μ.map (· * g)
  have he : ν D = μ D := by
    rw [show ν = _ from rfl, Measure.map_apply (measurable_mul_const g) ho.measurableSet,
        show (· * g) ⁻¹' D = (g * ·) ⁻¹' D from Set.ext h,measure_preimage_mul]
  have hp := isMulLeftInvariant_eq_smul ν μ
  have he' : ν = μ := by
    rw [hp] at he ⊢
    rw [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul] at he
    have hc' : (haarScalarFactor ν μ : ℝ≥0∞) = 1 :=
      (ENNReal.mul_left_inj (ho.measure_pos μ hn).ne' hc.measure_lt_top.ne).mp (by rwa [one_mul])
    rw [show haarScalarFactor ν μ = 1 by exact_mod_cast hc',one_smul]
  let R := (Homeomorph.mulRight g).toMeasurableEquiv
  let L := (Homeomorph.mulLeft g).toMeasurableEquiv
  let T := (· * g⁻¹) ⁻¹' D
  have hR := R.measurableEmbedding.setIntegral_map (μ := μ) f T
  have hL := L.measurableEmbedding.setIntegral_map (μ := μ) f T
  change (∫ y in T, f y ∂ν) = ∫ x in (· * g) ⁻¹' T, f (x*g) ∂μ at hR
  change (∫ y in T, f y ∂(μ.map (g * ·))) = ∫ x in (g * ·) ⁻¹' T, f (g*x) ∂μ at hL
  have hT : (· * g) ⁻¹' T = D := by
    ext x; simp [T]
  have hT' : (g * ·) ⁻¹' T = D := by
    ext x
    change g * x * g⁻¹ ∈ D ↔ x ∈ D
    rw [mul_assoc,← h (x*g⁻¹),inv_mul_cancel_right]
  rw [hT,he'] at hR
  rw [hT',IsMulLeftInvariant.map_mul_left_eq_self] at hL
  exact hR.symm.trans hL

end

variable (v : Place)
local instance secCountK (v : Place) : SecondCountableTopology (G (localRing v)) :=
  (embedP_isClosedEmbedding v).isEmbedding.secondCountableTopology

theorem avg_right (f : G (localRing v) → ℂ) (k : G (localRing v)) (hk : k ∈ ints v) :
    avgK v (fun x => f (x * k)) = avgK v f := by
  let D := (ints v : Set (G (localRing v)))
  have he (x : G (localRing v)) : x * k ∈ D ↔ k * x ∈ D :=
    ((ints v).mul_mem_cancel_right hk).trans ((ints v).mul_mem_cancel_left hk).symm
  have ht := (Homeomorph.mulLeft k).toMeasurableEquiv.measurableEmbedding.setIntegral_map
    (μ := haarK v) f D
  change (∫ x in D, f x ∂((haarK v).map (k * ·))) =
    ∫ x in (k * ·) ⁻¹' D, f (k*x) ∂haarK v at ht
  rw [IsMulLeftInvariant.map_mul_left_eq_self,
    show (k * ·) ⁻¹' D = D from Set.ext fun _ => (ints v).mul_mem_cancel_left hk] at ht
  exact (swap_integral (haarK v) D (ints_open v) (ints_compact v)
    ⟨1,(ints v).one_mem⟩ k he f).trans ht.symm

end
end Level23.Adelic.Principal
