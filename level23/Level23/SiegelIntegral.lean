module
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Holomorphic dependence for finite measures. A continuous majorant on
the half-plane gives uniform first derivative bounds on smaller discs
by the Cauchy estimate, independently of the integration variable.
-/
@[expose] public section
open MeasureTheory UpperHalfPlane Filter Topology Metric
open scoped Manifold
namespace Level23.Adelic.Siegel
noncomputable section

theorem integral_holo {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (F : ℍ → X → ℂ) (hm : ∀ z, AEStronglyMeasurable (F z) μ)
    (hd : ∀ x, MDiff (fun z => F z x)) (M : ℍ → ℝ) (hc : Continuous M)
    (hb : ∀ z x, ‖F z x‖ ≤ M z) :
    MDiff (fun z => ∫ x, F z x ∂μ) := by
  let G (z : ℂ) := F (ofComplex z)
  let U := {z : ℂ | 0 < z.im}
  have hu : IsOpen U := isOpen_upperHalfPlaneSet
  have H (x : X) (w : ℂ) (hw : w ∈ U) : DifferentiableAt ℂ (fun z => G z x) w :=
    ((UpperHalfPlane.mdifferentiable_iff.mp (hd x)) w hw).differentiableAt (hu.mem_nhds hw)
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hM : ContinuousAt (fun w : ℂ => M (ofComplex w)) z :=
    hc.continuousAt.comp (mdifferentiableAt_ofComplex hz).continuousAt
  have hloc : {w | w ∈ U ∧ M (ofComplex w) < M (ofComplex z) + 1} ∈ 𝓝 z :=
    inter_mem (hu.mem_nhds hz) (hM (Iio_mem_nhds (lt_add_one _)))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hloc
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hW (w) (hw : w ∈ ball z r) (y) (hy : y ∈ closedBall w r) :
      y ∈ U ∧ M (ofComplex y) < M (ofComplex z) + 1 := by
    apply hball
    have := dist_triangle y w z
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hy
    dsimp [r] at *
    linarith
  let G' (w : ℂ) (x : X) := deriv (fun v => G v x) w
  have hderiv (x : X) (w) (hw : w ∈ ball z r) :
      ‖G' w x‖ ≤ (M (ofComplex z) + 1) / r := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (DifferentiableOn.diffContOnCl ?_) ?_
    · intro y hy
      exact (H x y (hW w hw y (closure_ball_subset_closedBall hy)).1).differentiableWithinAt
    · intro y hy
      exact (hb _ _).trans (hW w hw y (sphere_subset_closedBall hy)).2.le
  have hmeas : AEStronglyMeasurable (G' z) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ))
      (f := fun t x => t⁻¹ • (G (z+t) x - G z x))
      (fun t => ((hm (ofComplex (z+t))).sub (hm (ofComplex z))).const_smul t⁻¹) ?_
    exact Eventually.of_forall fun x => (H x z hz).hasDerivAt.tendsto_slope_zero
  have hdiff (x : X) (w) (hw : w ∈ ball z r) :
      HasDerivAt (fun y => G y x) (G' w x) w :=
    (H x w (hW w hw w (mem_closedBall_self hr.le)).1).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G)
    (bound := fun _ => (M (ofComplex z) + 1) / r) (Metric.ball_mem_nhds z hr)
    (Eventually.of_forall fun _ => hm _)
    (Integrable.of_bound (hm _) _ (Eventually.of_forall (hb _))) (F' := G') hmeas
    (Eventually.of_forall hderiv) (integrable_const _) (Eventually.of_forall hdiff)).2.differentiableAt.differentiableWithinAt

end
end Level23.Adelic.Siegel
