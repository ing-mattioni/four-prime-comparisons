module
public import Level23.UnitaryComponents
public import Level23.UnitaryRestrictedTotal

/-!
The restricted Hilbert tensor product of the actual local representations,
with arbitrary local factors. The canonical map from the cyclic Gram
presentation is a surjective linear isometry.
-/
@[expose] public section
open scoped Classical
namespace Level23.Adelic.Automorphic.Tensor
noncomputable section

def base (v : Place) : Yp v := primeVector v 1

theorem base_unit (v : Place) : inner ℂ (base v) (base v) = 1 := prime_unit v 1

abbrev Tuple := Restricted.Tuple Yreal base
abbrev fullKernel := Restricted.kernel (R := Yreal) (u := base) base_unit
abbrev Full := fullKernel.Space

def pure (x : Tuple) : Full := fullKernel.generator x

theorem pure_pair (x y : Tuple) :
    inner ℂ (pure x) (pure y) = inner ℂ x.1 y.1 *
      ∏' v, inner ℂ (x.2.val v) (y.2.val v) :=
  fullKernel.inner_generator x y

def translated (g : G A) : Tuple :=
  (realVector (arch g),⟨fun v => primeVector v (atP v (finitePart g)),restricted g⟩)

theorem translated_pair (g h : G A) :
    inner ℂ (pure (translated g)) (pure (translated h)) = productKernel.K g h :=
  pure_pair _ _

theorem translated_total (W : Submodule ℂ Full) (hc : IsClosed (W : Set Full))
    (hw : ∀ g, pure (translated g) ∈ W) : W = ⊤ := by
  have hr : Restricted.Total (Set.range realVector) := by
    intro V hV hv
    exact real_total V hV fun g => hv (Set.mem_range_self g)
  have hp (v) : Restricted.Total (Set.range (primeVector v)) := by
    intro V hV hv
    exact prime_total v V hV fun g => hv (Set.mem_range_self g)
  refine Restricted.total (R := Yreal) (u := base) base_unit (p := fun v => Set.range (primeVector v))
    hr hp (fun v => Set.mem_range_self 1) W hc ?_
  intro x hx hy
  obtain ⟨g,hg⟩ := hx
  choose f hf using hy
  have he : ∀ᶠ v in Filter.cofinite, primeVector v (f v) = primeVector v 1 := by
    filter_upwards [x.2.property] with v hv
    exact (hf v).trans hv
  obtain ⟨a,ha,hb⟩ := realize g f he
  have hax : translated a = x := by
    refine Prod.ext ?_ (Subtype.ext (funext fun v => (hb v).trans (hf v)))
    change realVector (arch a) = _
    rw [ha,hg]
  rw [← hax]
  exact hw a

def extend : Product →ₗᵢ[ℂ] Full :=
  (productKernel.synth (fun g => pure (translated g)) translated_pair).fromCompletion

theorem extend_pure (g : G A) : extend (pureVector g) = pure (translated g) :=
  productKernel.synth_generator (fun g => pure (translated g)) translated_pair g

theorem extend_onto : Function.Surjective extend := by
  let W := LinearMap.range extend.toLinearMap
  have hc : IsClosed (W : Set Full) := extend.isometry.isClosedEmbedding.isClosed_range
  exact LinearMap.range_eq_top.mp
    (translated_total W hc fun g => ⟨pureVector g,extend_pure g⟩)

def fullEquiv : Product ≃ₗᵢ[ℂ] Full := LinearIsometryEquiv.ofSurjective extend extend_onto

def decomposition : Full ≃ₗᵢ[ℂ] Y := fullEquiv.symm.trans equivalence

theorem decomposition_translated (g : G A) :
    decomposition (pure (translated g)) = orbit g := by
  rw [← extend_pure]
  change equivalence (fullEquiv.symm (fullEquiv (pureVector g))) = _
  rw [fullEquiv.symm_apply_apply]
  exact assemble_pure g

end
end Level23.Adelic.Automorphic.Tensor
