module
public import Level23.SiegelBridge
public import Level23.LatticeTopology

/-! A finite adelic Siegel cover. The shell measure projected to the
determinant-one factor is finite on compact sets and left-invariant. -/
@[expose] public section
open MeasureTheory
open scoped MatrixGroups Pointwise ENNReal
namespace Level23.Adelic
namespace Siegel
noncomputable section

def pushed (μ : Measure (G A)) : Measure SL(2,ℝ) := (μ.restrict sector).map coord

theorem pushed_apply (μ : Measure (G A)) {T : Set SL(2,ℝ)} (h : MeasurableSet T) :
    pushed μ T = μ (coord ⁻¹' T ∩ sector) := by
  rw [pushed,Measure.map_apply coord_cont.measurable h,Measure.restrict_apply
    (h.preimage coord_cont.measurable)]

instance (μ : Measure (G A)) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (pushed μ) := by
  constructor
  intro T h
  rw [pushed_apply μ h.measurableSet]
  exact (compact_piece join_cont join_parts h).measure_lt_top

instance (μ : Measure (G A)) [μ.IsMulLeftInvariant] : (pushed μ).IsMulLeftInvariant := by
  constructor
  intro g
  ext T h
  rw [Measure.map_apply (measurable_const_mul _) h,
    pushed_apply μ (h.preimage (measurable_const_mul _)),pushed_apply μ h]
  let r := join (g : G ℝ) 1
  have he : coord ⁻¹' ((fun x => g * x) ⁻¹' T) ∩ sector =
      (fun x => r*x) ⁻¹' (coord ⁻¹' T ∩ sector) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_preimage,coord,sector,Set.mem_ofPred_eq,r,
      map_mul,arch_join,finite_join,Matrix.SpecialLinearGroup.coeToGL_det,one_mul,normalize_mul]
  rw [he,measure_preimage_mul]

end
end Siegel

open Siegel in
theorem adelic_siegel (μ : Measure (G A)) [μ.IsHaarMeasure] :
    ∃ S : Set (G A), MeasurableSet S ∧ μ S ≠ ⊤ ∧ ∀ x : G A, finitePart x ∈ K1 →
    (arch x).det.val ∈ Set.Icc (1:ℝ) 4 →
    ∃ γ : SL(2,ℤ), diagonal (modRat γ) * x ∈ S := by
  obtain ⟨T,ht,hfin,hcover⟩ := siegel_cover (pushed μ)
  rw [pushed_apply μ ht] at hfin
  refine ⟨_,(ht.preimage coord_cont.measurable).inter sector_closed.measurableSet,hfin,?_⟩
  intro x hx hd
  obtain ⟨γ,hγ⟩ := hcover (coord x)
  refine ⟨γ,?_,?_,?_⟩
  · rw [Set.mem_preimage,coord,map_mul,arch_diag,qReal_modRat]
    change normalize (((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) : G ℝ) * arch x) ∈ T
    rw [normalize_mul]
    exact hγ
  · rw [map_mul,finite_diag]
    exact integerBox_mul (finite_mod γ) ⟨hx.1.1,hx.2.1⟩
  · rw [map_mul,arch_diag,qReal_modRat,map_mul,mod_det,one_mul]
    exact hd

end Level23.Adelic
