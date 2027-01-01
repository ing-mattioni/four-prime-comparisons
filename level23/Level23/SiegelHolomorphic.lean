module
public import Level23.SiegelIntegral
public import Level23.LatticeTopology
public import Level23.UnitaryStrong
public import Level23.DimensionAdelic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Holomorphic matrix coefficients. Differentiate the Petersson integral on
the dense subspace, then pass to arbitrary linear functionals by the Riesz
representation theorem and locally uniform convergence. -/
@[expose] public section
open MeasureTheory UpperHalfPlane Filter Topology
open scoped MatrixGroups Manifold ComplexConjugate
namespace Level23.Adelic.Automorphic.Form
noncomputable section

variable (B : Form) (μ : Measure (G A)) [IsFiniteMeasure μ]
    (hμ : ∀ f h : space, B.B f h = ∫ x, conj (f.val x) * h.val x ∂μ)
    (hhol : ∀ x : G A, MDiff (fun z : ℍ => lift (x * point z) / (Real.sqrt z.im : ℂ)))

include hμ hhol in
theorem holo_dense (f : space) :
    MDiff (fun z : ℍ => inner ℂ (B.embed f) (B.π (point z) B.vector) / (Real.sqrt z.im : ℂ)) := by
  let V (z : ℍ) (x : G A) := conj (f.val x) * (lift (x * point z) / (Real.sqrt z.im : ℂ))
  have he (z : ℍ) : inner ℂ (B.embed f) (B.π (point z) B.vector) / (Real.sqrt z.im : ℂ) =
      ∫ x, V z x ∂μ := by
    rw [π_vector,inner_embed,hμ,← integral_div]
    simp only [V,translate,mul_div_assoc]
    rfl
  simp_rw [he]
  obtain ⟨C,hC⟩ := bound f
  obtain ⟨D,hD⟩ := bounded
  have hn (z : ℍ) : Real.sqrt z.im ≠ 0 := (Real.sqrt_pos.mpr z.im_pos).ne'
  refine Siegel.integral_holo μ V ?_ ?_ (fun z => C * (D / Real.sqrt z.im)) ?_ ?_
  · intro z
    exact ((continuous_star.comp (Automorphic.continuous f)).mul
      ((lift_continuous.comp (continuous_id.mul continuous_const)).div_const _)).aestronglyMeasurable
  · intro x
    exact mdifferentiable_const.mul (hhol x)
  · exact continuous_const.mul (continuous_const.div continuous_im.sqrt hn)
  · intro z x
    simp only [V,norm_mul,Complex.norm_conj,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (hC _) (div_le_div_of_nonneg_right (hD _) (Real.sqrt_nonneg _))
      (by positivity) (le_trans (norm_nonneg _) (hC x))

theorem section_cont : Continuous point :=
  join_cont.comp ((Matrix.SpecialLinearGroup.continuous_toGL.comp
    UpperHalfPlane.continuous_toSL2R).prodMk continuous_const)

theorem holo_pass (v : B.H) :
    TendstoLocallyUniformlyOn
      (fun u (z : ℂ) => inner ℂ u (B.π (point (ofComplex z)) B.vector) /
        (Real.sqrt (ofComplex z).im : ℂ))
      (fun z => inner ℂ v (B.π (point (ofComplex z)) B.vector) /
        (Real.sqrt (ofComplex z).im : ℂ))
      (𝓝[Set.range B.embed] v) {z | 0 < z.im} := by
  apply isOpen_upperHalfPlaneSet.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  let l := (𝓝[Set.range B.embed] v) ×ˢ 𝓝 z
  have ht : Tendsto (fun p : B.H × ℂ => ofComplex p.2) l (𝓝 (ofComplex z)) :=
    (mdifferentiableAt_ofComplex hz).continuousAt.tendsto.comp tendsto_snd
  have hV := (((B.strong B.vector).comp section_cont).tendsto _).comp ht
  have hs := ((Complex.continuous_ofReal.comp continuous_im.sqrt).tendsto _).comp ht
  have hn : (Real.sqrt (ofComplex z).im : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (ofComplex z).im_pos).ne'
  have hu : Tendsto (fun p : B.H × ℂ => p.1) l (𝓝 v) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  exact (((tendsto_const_nhds.inner hV).div hs hn).prodMk_nhds
    ((hu.inner hV).div hs hn)).mono_right (nhds_le_uniformity _)

include hμ hhol in
theorem holo_vector (L : B.H →L[ℂ] ℂ) :
    MDiff (fun z : ℍ => L (B.π (point z) B.vector) / (Real.sqrt z.im : ℂ)) := by
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℂ B.H).surjective L
  let _ := B.dense.nhdsWithin_neBot v
  apply UpperHalfPlane.mdifferentiable_iff.mpr
  apply (B.holo_pass v).differentiableOn _ isOpen_upperHalfPlaneSet
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨f,rfl⟩ := hu
  exact UpperHalfPlane.mdifferentiable_iff.mp (B.holo_dense μ hμ hhol f)

end
end Level23.Adelic.Automorphic.Form
