module
public import Level23.UniPSSmooth
public import Level23.UniPSEigen
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Continuity, the one-dimensional local invariant line and irreducibility
in the Hilbert completion of the normalized principal series. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Principal (Mat)

local instance instPrimeCellSimple (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

namespace Param

variable {v : Place} [Spec v] (P : Param v)

theorem continuous_embed (f : P.smooth) :
    Continuous (fun g => P.π g (P.embed f)) := by
  simp_rw [P.π_embed]
  exact ((P.translate_lc f).comp P.embed).continuous

theorem strong (x : P.H) : Continuous (fun g => P.π g x) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨f,hf⟩ := P.dense.exists_dist_lt x hε
  refine ⟨_,P.continuous_embed f,fun g => he ?_⟩
  rw [LinearIsometryEquiv.dist_map]
  exact hf

theorem joint : Continuous (fun p : Mat v × P.H => P.π p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,x⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : ∀ᶠ y : Mat v × P.H in 𝓝 (g,x), dist (P.π y.1 x) (P.π g x) < ε/2 :=
    Metric.tendsto_nhds.mp (((P.strong x).comp continuous_fst).tendsto (g,x)) _ (half_pos hε)
  have h₂ : ∀ᶠ y : Mat v × P.H in 𝓝 (g,x), dist y.2 x < ε/2 :=
    Metric.tendsto_nhds.mp (continuous_snd.tendsto (g,x)) _ (half_pos hε)
  filter_upwards [h₁,h₂] with y hy hz
  refine lt_of_le_of_lt (dist_triangle _ (P.π y.1 x) _) ?_
  rw [LinearIsometryEquiv.dist_map]
  exact lt_of_lt_of_eq (add_lt_add hz hy) (add_halves ε)

theorem fixed_line (x : P.H) (hx : ∀ k ∈ levelP v, P.π k x = x) :
    ∃ c : ℂ, x = c • P.unit := by
  obtain ⟨f,hf,rfl⟩ :=
    P.compact_fixed (levelP v) (levelP_open v) (levelP_compact v) x hx
  have he : f = f.val 1 • P.seed :=
    Subtype.ext (funext fun g => P.fixed_unique _ f.property hf g)
  refine ⟨f.val 1 / P.scalar,?_⟩
  rw [unit,smul_smul,div_mul_cancel₀ _ P.scalar_ne,vector,← map_smul]
  exact congrArg P.embed he

theorem commutant (T : P.H →L[ℂ] P.H) (ht : ∀ g x, T (P.π g x) = P.π g (T x)) :
    ∃ c : ℂ, ∀ x, T x = c • x := by
  obtain ⟨c,hc⟩ := P.fixed_line (T P.unit) (fun k hk =>
    by rw [← ht,P.act_level k hk])
  let D := T - c • ContinuousLinearMap.id ℂ P.H
  have hd : D.ker = ⊤ := by
    refine P.total D.ker D.isClosed_ker (fun g => ?_)
    change T (P.π g P.unit) - c • P.π g P.unit = 0
    rw [ht,hc,map_smul,sub_self]
  refine ⟨c,fun x => sub_eq_zero.mp ?_⟩
  exact (show x ∈ D.ker by rw [hd]; exact Submodule.mem_top)

theorem projection_commutes (W : Submodule ℂ P.H) [W.HasOrthogonalProjection]
    (hw : ∀ g x, x ∈ W → P.π g x ∈ W) (g : Mat v) (x : P.H) :
    W.starProjection (P.π g x) = P.π g (W.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hw _ _ (W.starProjection_apply_mem _)
  · intro w h
    let u := P.π g⁻¹ w
    have hu : u ∈ W := hw _ _ h
    have he : P.π g u = w := by
      change P.U g (P.U g⁻¹ w) = w
      rw [← P.U_mul,mul_inv_cancel,P.U_one]
    rw [← he,← map_sub,LinearIsometryEquiv.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero _ _ hu

theorem irreducible (W : Submodule ℂ P.H) (hc : IsClosed (W : Set P.H))
    (hw : ∀ g x, x ∈ W → P.π g x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let _ : CompleteSpace W := hc.completeSpace_coe
  obtain ⟨c,hs⟩ := P.commutant W.starProjection (P.projection_commutes W hw)
  by_cases h : c = 0
  · left
    apply bot_unique
    intro x hx
    have he := W.starProjection_mem_subspace_eq_self ⟨x,hx⟩
    rw [hs,h,zero_smul] at he
    exact (Submodule.mem_bot ℂ).mpr he.symm
  · right
    apply top_unique
    intro x _
    have hm := W.starProjection_apply_mem x
    rw [hs] at hm
    simpa [smul_smul,h] using W.smul_mem c⁻¹ hm

end Param
end
end Level23.Adelic.Uniform
