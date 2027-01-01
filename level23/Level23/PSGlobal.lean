module
public import Level23.PSComparison
public import Level23.UnitaryCanonical

/-! The global restricted tensor product of the actual principal-series models.
Its Hilbert norm is built directly from the compact norms in normalized induction. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Adelic.Principal.Global
open Automorphic
noncomputable section

local instance instPrimePSGlobal (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable (P : ∀ v, Param v)

def base (v : Place) : (P v).H := (P v).unit

theorem base_unit (v : Place) : inner ℂ (base P v) (base P v) = 1 := by
  rw [inner_self_eq_norm_sq_to_K,base,(P v).norm_unit]
  simp

abbrev Tuple := Restricted.Tuple Tensor.Yreal (base P)
abbrev kernel := Restricted.kernel (R := Tensor.Yreal) (u := base P) (base_unit P)
abbrev Full := (kernel P).Space

def pure (x : Tuple P) : Full P := (kernel P).generator x

theorem pure_inner (x y : Tuple P) :
    inner ℂ (pure P x) (pure P y) = inner ℂ x.1 y.1 *
      ∏' v, inner ℂ (x.2.val v) (y.2.val v) :=
  (kernel P).inner_generator x y

def reference : Tuple P :=
  (Tensor.realVector 1,⟨base P,Filter.Eventually.of_forall fun _ => rfl⟩)

/-- Apply the local principal-series intertwiners to the individual factors. -/
def identify : Tuple P ≃ Tensor.Tuple where
  toFun x := (x.1,⟨fun v => (P v).intertwiner (x.2.val v),by
    filter_upwards [x.2.property] with v hv
    rw [hv,base,Param.intertwiner_unit,Tensor.base]⟩)
  invFun x := (x.1,⟨fun v => (P v).intertwiner.symm (x.2.val v),by
    filter_upwards [x.2.property] with v hv
    rw [hv,Tensor.base,← (P v).intertwiner_unit,LinearIsometryEquiv.symm_apply_apply,base]⟩)
  left_inv x := Prod.ext rfl (Subtype.ext (funext fun v =>
    (P v).intertwiner.symm_apply_apply _))
  right_inv x := Prod.ext rfl (Subtype.ext (funext fun v =>
    (P v).intertwiner.apply_symm_apply _))

theorem identify_reference : identify P (reference P) = Tensor.reference :=
  Prod.ext rfl (Subtype.ext (funext fun v => (P v).intertwiner_unit))

theorem identify_inner (x y : Tuple P) :
    inner ℂ (Tensor.pure (identify P x)) (Tensor.pure (identify P y)) =
    (kernel P).K x y := by
  rw [Tensor.pure_pair]
  change inner ℂ x.1 y.1 * (∏' v, inner ℂ ((P v).intertwiner (x.2.val v))
    ((P v).intertwiner (y.2.val v))) = Restricted.k x y
  simp only [Restricted.k,LinearIsometryEquiv.inner_map_map]

def transport : Full P →ₗᵢ[ℂ] Tensor.Full :=
  ((kernel P).synth (fun x => Tensor.pure (identify P x)) (identify_inner P)).fromCompletion

theorem transport_pure (x : Tuple P) :
    transport P (pure P x) = Tensor.pure (identify P x) :=
  (kernel P).synth_generator _ (identify_inner P) x

theorem transport_onto : Function.Surjective (transport P) := by
  let W := LinearMap.range (transport P).toLinearMap
  have hc : IsClosed (W : Set Tensor.Full) :=
    (transport P).isometry.isClosedEmbedding.isClosed_range
  apply LinearMap.range_eq_top.mp
  apply Tensor.fullKernel.total W hc
  intro x
  obtain ⟨y,rfl⟩ := (identify P).surjective x
  exact ⟨pure P y,transport_pure P y⟩

def unitary : Full P ≃ₗᵢ[ℂ] Tensor.Full :=
  LinearIsometryEquiv.ofSurjective (transport P) (transport_onto P)

theorem unitary_pure (x : Tuple P) : unitary P (pure P x) = Tensor.pure (identify P x) :=
  transport_pure P x

def assemble : Full P ≃ₗᵢ[ℂ] petersson.H := (unitary P).trans Tensor.decomposition

theorem assemble_pure (x : Tuple P) :
    assemble P (pure P x) = Tensor.decomposition (Tensor.pure (identify P x)) := by
  change Tensor.decomposition (unitary P (pure P x)) = _
  rw [unitary_pure]

theorem assemble_reference :
    assemble P (pure P (reference P)) = Tensor.scalar • petersson.vector := by
  rw [assemble_pure,identify_reference,Tensor.decomposition_reference]

end
end Level23.Adelic.Principal.Global
