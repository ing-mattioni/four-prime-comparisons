module
public import Level23.UniHilbL2
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Continuity on the entire cuspidal subspace. The sections representing
its generators are square-integrable and continuous, but need not be bounded.
Apply Fatou's lemma to a sum of two translates and use the parallelogram law. -/
@[expose] public section
open NumberField MeasureTheory Matrix.GeneralLinearGroup Filter
open scoped ENNReal ComplexConjugate InnerProductSpace Topology
namespace Level23.Adelic.Uniform
noncomputable section

open Automorphic (Ambient volume23 sectionTranslate sectionTranslate_ae returnPoint)
open scoped Automorphic
variable (D : Datum)

variable {D} in
theorem IsCusp.continuous_translate {f : G A → ℂ} (hf : (IsCusp D) f)
    (h : MemLp f 2 volume23) : Continuous (fun g => sectionTranslate g (h.toLp f)) := by
  let V := fun g => sectionTranslate g (h.toLp f)
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change ∀ᶠ y in 𝓝 g, dist (V y) (V g) < ε
  by_contra hb
  have hbad : ∃ᶠ y in 𝓝 g, ε ≤ dist (V y) (V g) := by
    simpa only [not_eventually,not_lt] using hb
  let l := 𝓝 g ⊓ 𝓟 {y | ε ≤ dist (V y) (V g)}
  have : NeBot l := frequently_iff_neBot.mp hbad
  let C := 4 * ‖V g‖ ^ 2 - ε ^ 2
  let W := fun (y x : G A) => f (x*y) + f (x*g)
  have hw (y) : MemLp (W y) 2 volume23 := (hf.translate_mem h y).add (hf.translate_mem h g)
  have hn (y) : eLpNorm (W y) 2 volume23 = ENNReal.ofReal ‖V y + V g‖ := by
    unfold V
    rw [hf.translate_toLp h y,hf.translate_toLp h g,
      ← MemLp.toLp_add,Lp.norm_toLp]
    exact (ENNReal.ofReal_toReal (hw y).eLpNorm_ne_top).symm
  have hbound : ∀ᶠ y in l, ‖V y + V g‖ ^ 2 ≤ C := by
    refine eventually_inf_principal.mpr (Eventually.of_forall fun y hy => ?_)
    change ε ≤ dist (V y) (V g) at hy
    rw [dist_eq_norm] at hy
    have he : ‖V y‖ = ‖V g‖ :=
      ((sectionTranslate y).norm_map _).trans ((sectionTranslate g).norm_map _).symm
    have ha := parallelogram_law_with_norm ℂ (V y) (V g)
    rw [he] at ha
    unfold C
    linarith [sq_le_sq' (by linarith : -‖V y - V g‖ ≤ ε) hy]
  have hle : eLpNorm (W g) 2 volume23 ≤ ENNReal.ofReal (Real.sqrt C) := by
    refine Lp.eLpNorm_le_of_ae_tendsto (u := l) (f := W) ?_
      (fun y => (hw y).aestronglyMeasurable) (hw g).aestronglyMeasurable ?_
    · filter_upwards [hbound] with y hy
      rw [hn]
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hy)
    · refine Eventually.of_forall fun x => ?_
      have hc : Continuous (fun y : G A => W y x) :=
        (hf.1.comp (continuous_const.mul continuous_id)).add continuous_const
      exact (hc.tendsto g).mono_left inf_le_left
  rw [hn,ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg C)] at hle
  obtain ⟨y,hy⟩ := hbound.exists
  have hc : 0 ≤ C := (sq_nonneg _).trans hy
  have hx := (Real.le_sqrt (norm_nonneg _) hc).mp hle
  unfold C at hx
  have ha := parallelogram_law_with_norm ℂ (V g) (V g)
  rw [sub_self,norm_zero] at ha
  linarith [sq_pos_of_pos hε]

theorem sectionTranslate_strong (v : Ambient) (hv : v ∈ (cuspL2 D)) :
    Continuous (fun g => sectionTranslate g v) := by
  let S := {F : Ambient | ∃ f : G A → ℂ, (IsCusp D) f ∧ ∃ h : MemLp f 2 volume23, h.toLp f = F}
  have hs (w : Ambient) (hw : w ∈ Submodule.span ℂ S) :
      Continuous (fun g => sectionTranslate g w) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨f,hf,h,rfl⟩ := hw
      exact hf.continuous_translate h
    | zero => simp only [map_zero]; exact continuous_const
    | add x y _ _ hx hy =>
      simp only [map_add]
      exact hx.add hy
    | smul a x _ hx =>
      simp only [map_smul]
      exact (continuous_const (y := a)).smul hx
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hu
  change v ∈ closure (Submodule.span ℂ S : Set Ambient) at hv
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp hv ε hε
  refine ⟨_,hs w hw,fun g => he ?_⟩
  rw [LinearIsometry.dist_map]
  exact hd

theorem cusp_strong (v : (cuspL2 D)) : Continuous (fun g => (cuspAction D) g v) :=
  continuous_induced_rng.mpr (sectionTranslate_strong D v.val v.property)

theorem cusp_joint : Continuous (fun t : G A × (cuspL2 D) => (cuspAction D) t.1 t.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,v⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : ∀ᶠ t : G A × (cuspL2 D) in 𝓝 (g,v), dist ((cuspAction D) t.1 v) ((cuspAction D) g v) < ε/2 :=
    Metric.tendsto_nhds.mp (((cusp_strong D v).comp continuous_fst).tendsto (g,v)) _ (half_pos hε)
  have h₂ : ∀ᶠ t : G A × (cuspL2 D) in 𝓝 (g,v), dist t.2 v < ε/2 :=
    Metric.tendsto_nhds.mp (continuous_snd.tendsto (g,v)) _ (half_pos hε)
  filter_upwards [h₁,h₂] with t ht ht'
  refine lt_of_le_of_lt (dist_triangle _ ((cuspAction D) t.1 v) _) ?_
  rw [LinearIsometryEquiv.dist_map]
  exact lt_of_lt_of_eq (add_lt_add ht' ht) (add_halves ε)

instance cuspL2_complete : CompleteSpace (cuspL2 D) :=
  (show IsClosed ((cuspL2 D) : Set Ambient) from Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem realize_equivariant (g : G A) (v : (petersson D).H) :
    (realize D) ((petersson D).π g v) = sectionTranslate g ((realize D) v) := by
  refine (petersson D).dense.induction_on v (isClosed_eq
    ((realize D).continuous.comp ((petersson D).π g).continuous)
    ((sectionTranslate g).continuous.comp (realize D).continuous)) ?_
  intro f
  rw [Form.π_embed,realize_embed,realize_embed]
  exact ((space_cusp D f).translate_toLp (memL2 D f) g).symm

/-- On all vectors, one must evaluate an L² representative at the return point,
since an arbitrary representative need not be invariant outside the domain. -/
theorem realize_translate_all (g : G A) (v : (petersson D).H) :
    ((realize D) ((petersson D).π g v) : G A → ℂ) =ᵐ[volume23] fun x => (realize D) v (returnPoint (x*g)) := by
  rw [realize_equivariant]
  exact sectionTranslate_ae g ((realize D) v)

def cuspEmbedding : (petersson D).H →ₗᵢ[ℂ] (cuspL2 D) where
  toLinearMap := (realize D).toLinearMap.codRestrict (cuspL2 D) (realize_cuspidal D)
  norm_map' v := (realize D).norm_map v

theorem cuspEmbedding_val (v : (petersson D).H) : ((cuspEmbedding D) v).val = (realize D) v := rfl

theorem cuspEmbedding_closed : IsClosed (Set.range (cuspEmbedding D)) :=
  (cuspEmbedding D).isometry.isClosedEmbedding.isClosed_range

theorem cusp_equivariant (g : G A) (v : (petersson D).H) :
    (cuspEmbedding D) ((petersson D).π g v) = (cuspAction D) g ((cuspEmbedding D) v) :=
  Subtype.ext (realize_equivariant D g v)

theorem cusp_vector :
    (((cuspEmbedding D) (petersson D).vector).val : G A → ℂ) =ᵐ[volume23] D.lift := by
  rw [cuspEmbedding_val,Form.vector,realize_embed]
  exact includeL2_ae D (generator D)

theorem cusp_occurrence :
    ∃! T : (petersson D).H →ₗᵢ[ℂ] (cuspL2 D),
      ((T (petersson D).vector).val : G A → ℂ) =ᵐ[volume23] D.lift ∧
        ∀ g v, T ((petersson D).π g v) = (cuspAction D) g (T v) := by
  refine ⟨(cuspEmbedding D),⟨cusp_vector D,cusp_equivariant D⟩,?_⟩
  rintro T ⟨ht,ht'⟩
  have he : T (petersson D).vector = (cuspEmbedding D) (petersson D).vector :=
    Subtype.ext (Lp.ext (ht.trans (cusp_vector D).symm))
  let T₀ := T.toContinuousLinearMap - (cuspEmbedding D).toContinuousLinearMap
  have hd : T₀.ker = ⊤ := by
    refine (petersson D).cyclic T₀.ker T₀.isClosed_ker fun g => ?_
    change T ((petersson D).π g (petersson D).vector) - (cuspEmbedding D) ((petersson D).π g (petersson D).vector) = 0
    rw [ht',cusp_equivariant,he,sub_self]
  apply LinearIsometry.ext
  intro v
  have hv : v ∈ T₀.ker := hd.symm ▸ Submodule.mem_top
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hv)

def cuspImage : Submodule ℂ (cuspL2 D) := LinearMap.range (cuspEmbedding D).toLinearMap

theorem cuspImage_ne_bot : (cuspImage D) ≠ ⊥ := by
  intro h
  have hx : (cuspEmbedding D) (petersson D).vector ∈ (cuspImage D) := ⟨_,rfl⟩
  rw [h,Submodule.mem_bot] at hx
  exact (petersson D).vector_ne_zero ((cuspEmbedding D).injective (hx.trans (map_zero _).symm))

theorem cuspImage_cyclic :
    (cuspImage D) = (Submodule.span ℂ
      (Set.range fun g => (cuspAction D) g ((cuspEmbedding D) (petersson D).vector))).topologicalClosure := by
  let W := (Submodule.span ℂ
    (Set.range fun g => (cuspAction D) g ((cuspEmbedding D) (petersson D).vector))).topologicalClosure
  have hc : IsClosed (W : Set (cuspL2 D)) := Submodule.isClosed_topologicalClosure _
  apply le_antisymm
  · have he : W.comap (cuspEmbedding D).toLinearMap = ⊤ := by
      refine (petersson D).cyclic _ (hc.preimage (cuspEmbedding D).continuous) fun g => ?_
      change (cuspEmbedding D) ((petersson D).π g (petersson D).vector) ∈ W
      rw [cusp_equivariant]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,rfl⟩)
    rintro v ⟨x,rfl⟩
    exact (show x ∈ W.comap (cuspEmbedding D).toLinearMap by rw [he]; exact Submodule.mem_top)
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (cuspEmbedding_closed D)
    rintro v ⟨g,rfl⟩
    exact ⟨_,cusp_equivariant D g (petersson D).vector⟩

theorem cuspImage_stable (g : G A) (v : (cuspL2 D)) (hv : v ∈ (cuspImage D)) : (cuspAction D) g v ∈ (cuspImage D) := by
  obtain ⟨x,hx⟩ := hv
  change (cuspEmbedding D) x = v at hx
  subst v
  exact ⟨_,cusp_equivariant D g x⟩

theorem cuspImage_irreducible (hilbert_irreducible : (petersson D).Irreducible) (W : Submodule ℂ (cuspL2 D)) (hw : W ≤ (cuspImage D))
    (hc : IsClosed (W : Set (cuspL2 D))) (hi : ∀ g, ∀ v ∈ W, (cuspAction D) g v ∈ W) :
    W = ⊥ ∨ W = (cuspImage D) := by
  let V := W.comap (cuspEmbedding D).toLinearMap
  have hc' : IsClosed (V : Set (petersson D).H) := hc.preimage (cuspEmbedding D).continuous
  have hi' : (petersson D).Invariant V := by
    intro g v hv
    change (cuspEmbedding D) ((petersson D).π g v) ∈ W
    rw [cusp_equivariant]
    exact hi g _ hv
  rcases hilbert_irreducible V hc' hi' with h|h
  · left
    apply bot_unique
    intro v hv
    obtain ⟨x,hx⟩ := hw hv
    have hm : x ∈ V := (show (cuspEmbedding D).toLinearMap x ∈ W by rwa [hx])
    rw [h,Submodule.mem_bot] at hm
    rw [← hx,hm,map_zero]
    exact Submodule.zero_mem _
  right
  refine le_antisymm hw ?_
  rintro v ⟨x,rfl⟩
  exact (show x ∈ V by rw [h]; exact Submodule.mem_top)

end
end Level23.Adelic.Uniform
