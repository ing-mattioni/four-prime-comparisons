module
public import Level23.HZeroCuspAction
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Continuity on the entire cuspidal subspace. The sections representing
its generators are square-integrable and continuous, but need not be bounded.
Apply Fatou's lemma to a sum of two translates and use the parallelogram law. -/
@[expose] public section
open NumberField MeasureTheory Matrix.GeneralLinearGroup Filter
open scoped ENNReal ComplexConjugate InnerProductSpace Topology
namespace Level23.Adelic.Automorphic
noncomputable section

theorem IsCusp.continuous_translate {f : G A → ℂ} (hf : IsCusp f)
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

theorem sectionTranslate_strong (v : Ambient) (hv : v ∈ cuspL2) :
    Continuous (fun g => sectionTranslate g v) := by
  let S := {F : Ambient | ∃ f : G A → ℂ, IsCusp f ∧ ∃ h : MemLp f 2 volume23, h.toLp f = F}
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

theorem cusp_strong (v : cuspL2) : Continuous (fun g => cuspAction g v) :=
  continuous_induced_rng.mpr (sectionTranslate_strong v.val v.property)

theorem cusp_joint : Continuous (fun t : G A × cuspL2 => cuspAction t.1 t.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,v⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : ∀ᶠ t : G A × cuspL2 in 𝓝 (g,v), dist (cuspAction t.1 v) (cuspAction g v) < ε/2 :=
    Metric.tendsto_nhds.mp (((cusp_strong v).comp continuous_fst).tendsto (g,v)) _ (half_pos hε)
  have h₂ : ∀ᶠ t : G A × cuspL2 in 𝓝 (g,v), dist t.2 v < ε/2 :=
    Metric.tendsto_nhds.mp (continuous_snd.tendsto (g,v)) _ (half_pos hε)
  filter_upwards [h₁,h₂] with t ht ht'
  refine lt_of_le_of_lt (dist_triangle _ (cuspAction t.1 v) _) ?_
  rw [LinearIsometryEquiv.dist_map]
  exact lt_of_lt_of_eq (add_lt_add ht' ht) (add_halves ε)

end
end Level23.Adelic.Automorphic
