module
public import Level23.LatticeQuotient
public import Level23.UnitaryEigen
public import Mathlib.MeasureTheory.Function.L2Space

/-!
Realization in L² on a measurable section. The cuspidal subspace is the
closed span of restrictions of continuous square-integrable cusp functions
with central character omega. Values of the dense vectors refer to actual
representatives and hence remain meaningful on individual unipotent orbits.
-/
@[expose] public section
open NumberField MeasureTheory Matrix.GeneralLinearGroup
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Level23.Adelic.Automorphic
noncomputable section

abbrev Ambient := Lp ℂ 2 volume23

def IsCusp (f : G A → ℂ) : Prop :=
  Continuous f ∧ (∀ q x, f (diagonal q * x) = f x) ∧
  (∀ (u : Aˣ) x, f (x * scalar2 u) = omega (QuotientGroup.mk u) * f x) ∧
  (∀ x, (∫ z, period x f z ∂μ) = (0:ℂ))

def cuspL2 : Submodule ℂ Ambient :=
  (Submodule.span ℂ {F : Ambient | ∃ f : G A → ℂ, IsCusp f ∧ ∃ h : MemLp f 2 volume23,
    h.toLp f = F}).topologicalClosure

theorem space_cusp (f : space) : IsCusp f.val := by
  refine ⟨continuous f,rational f,?_,cusp f⟩
  intro u x
  exact congrFun (congrArg Subtype.val (central_character f u)) x

theorem memL2 (f : space) : MemLp f.val 2 volume23 := by
  obtain ⟨C,h⟩ := bound f
  exact MemLp.of_bound (continuous f).aestronglyMeasurable C (Filter.Eventually.of_forall h)

def includeL2 : space →ₗ[ℂ] Ambient where
  toFun f := (memL2 f).toLp f.val
  map_add' f h := MemLp.toLp_add (memL2 f) (memL2 h)
  map_smul' c f := MemLp.toLp_const_smul c (memL2 f)

theorem includeL2_ae (f : space) : (includeL2 f : G A → ℂ) =ᵐ[volume23] f.val :=
  (memL2 f).coeFn_toLp

theorem include_inner (f h : space) :
    inner ℂ (includeL2 f) (includeL2 h) = petersson.B f h := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [includeL2_ae f,includeL2_ae h] with x hx hy
  rw [hx,hy,RCLike.inner_apply,mul_comm]

theorem include_norm (f : space) : ‖includeL2 f‖ = ‖petersson.embed f‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (petersson.embed f),
    include_inner,Form.inner_embed]

def realize : petersson.H →ₗᵢ[ℂ] Ambient :=
  includeL2.extendOfIsometry petersson.dense include_norm

theorem realize_embed (f : space) : realize (petersson.embed f) = includeL2 f :=
  includeL2.extendOfIsometry_eq petersson.dense include_norm f

theorem realize_cuspidal (v : petersson.H) : realize v ∈ cuspL2 := by
  have hc : IsClosed (cuspL2 : Set Ambient) := Submodule.isClosed_topologicalClosure _
  refine petersson.dense.induction_on v (hc.preimage realize.continuous) ?_
  intro f
  rw [realize_embed]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    (show includeL2 f ∈ {F : Ambient | ∃ u : G A → ℂ, IsCusp u ∧ ∃ h : MemLp u 2 volume23,
        h.toLp u = F} from ⟨_,space_cusp f,memL2 f,rfl⟩))

theorem realize_translate (f : space) (g : G A) :
    (realize (petersson.π g (petersson.embed f)) : G A → ℂ) =ᵐ[volume23] fun x => f.val (x * g) := by
  rw [Form.π_embed,realize_embed]
  exact includeL2_ae _

end
end Level23.Adelic.Automorphic
