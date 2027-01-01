module
public import Level23.UnitaryAction
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Continuity for the genuine adelic topology and cyclicity after completion. -/
@[expose] public section
open scoped Topology
open Filter
namespace Level23.Adelic.Automorphic.Form
noncomputable section
variable (B : Form)

/-- On the dense subspace, weak continuity implies norm continuity by unitarity. -/
theorem continuous_embed (f : space) :
    Continuous (fun g => B.π g (B.embed f)) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun h => dist (B.π h (B.embed f)) (B.π g (B.embed f))) := by
    have he (h) : dist (B.π h (B.embed f)) (B.π g (B.embed f)) =
        Real.sqrt (‖B.embed f‖ ^ 2 - 2 * (B.B (action g f) (action h f)).re +
          ‖B.embed f‖ ^ 2) := by
      rw [dist_comm,dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),norm_sub_sq (𝕜 := ℂ),
        LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,π_embed,π_embed,inner_embed]
      rfl
    simp_rw [he]
    exact ((continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp (B.coeff (action g f) f)))).add continuous_const).sqrt
  exact hc.tendsto' _ _ (dist_self _)

/-- Strong continuity on the Hilbert completion. -/
theorem strong (v : B.H) : Continuous (fun g => B.π g v) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨f,hf⟩ := B.dense.exists_dist_lt v hε
  refine ⟨_,B.continuous_embed f,fun g => he ?_⟩
  rw [LinearIsometryEquiv.dist_map]
  exact hf

/-- Joint continuity is a consequence of strong continuity and the isometry law. -/
theorem joint : Continuous (fun p : G A × B.H => B.π p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,v⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : ∀ᶠ x : G A × B.H in 𝓝 (g,v), dist (B.π x.1 v) (B.π g v) < ε/2 :=
    Metric.tendsto_nhds.mp (((B.strong v).comp continuous_fst).tendsto (g,v)) _ (half_pos hε)
  have h₂ : ∀ᶠ x : G A × B.H in 𝓝 (g,v), dist x.2 v < ε/2 :=
    Metric.tendsto_nhds.mp (continuous_snd.tendsto (g,v)) _ (half_pos hε)
  filter_upwards [h₁,h₂] with x hx hy
  refine lt_of_le_of_lt (dist_triangle _ (B.π x.1 v) _) ?_
  rw [LinearIsometryEquiv.dist_map]
  exact lt_of_lt_of_eq (add_lt_add hy hx) (add_halves ε)
end
end Level23.Adelic.Automorphic.Form
