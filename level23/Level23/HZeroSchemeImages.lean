module
public import Level23.HZeroSchemeProjective

/-!
# Simple subrepresentations on geometric points

Pullback to the embeddings identifies the actual subspace of functions
on geometric points with the image of a unique projector over k.
-/
@[expose] public section

namespace Level23.ArtinMotive.Geometry
noncomputable section

open Artin CubicField
local notation "Ω" => Points F
local notation "σ" => pointsAction F
local notation "τ" => geometricAction F

variable {k : Type*} [Field k]
variable (W : Subrepresentation (hZero k τ))

def pulled : Subrepresentation (hZero k σ) where
  toSubmodule := W.toSubmodule.comap (hZeroEquiv F k).symm.toLinearEquiv.toLinearMap
  apply_mem_toSubmodule g := by
    intro x hx
    change (hZeroEquiv F k).symm.toIntertwiningMap (hZero k σ g x) ∈ W.toSubmodule
    rw [(hZeroEquiv F k).symm.toIntertwiningMap.isIntertwining]
    exact W.apply_mem_toSubmodule g hx

def pulled_equiv : W.toRepresentation.Equiv (pulled W).toRepresentation := by
  let e := hZeroEquiv F k
  let l : W.toSubmodule ≃ₗ[k] (pulled W).toSubmodule :=
    { toFun := fun x ↦ ⟨e x.val,show e.symm (e x.val) ∈ W.toSubmodule by
        rw [e.symm_apply_apply]
        exact x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val,y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (e.toLinearEquiv.map_add x.val y.val)
      map_smul' := fun a x ↦ Subtype.ext (e.toLinearEquiv.map_smul a x.val) }
  exact .mk l fun g ↦ LinearMap.ext (fun x ↦
    Subtype.ext (LinearMap.congr_fun (e.isIntertwining' g) x.val))

theorem pulled_rank :
    Module.finrank k W.toSubmodule = Module.finrank k (pulled W).toSubmodule :=
  (pulled_equiv W).toLinearEquiv.finrank_eq

variable [CharZero k]

/-- Every geometric subspace, even when reducible, has a unique projector
in the basis indexed by field embeddings. -/
theorem geometric_projector : ∃! P : CubicProjector k, P.image = pulled W :=
  CubicProjector.unique_projector (pulled W)

/-- The isomorphism of representations uses the Galois action on genuine
scheme-theoretic points and works over the original coefficient field. -/
theorem geometric_equiv (hs : W.toRepresentation.IsIrreducible) :
    ∃ P : CubicProjector k, P.rep.IsIrreducible ∧ Nonempty (W.toRepresentation.Equiv P.rep) := by
  obtain ⟨P,hP,_⟩ := geometric_projector W
  have e := pulled_equiv W
  rw [← hP] at e
  exact ⟨P,(CubicProjector.equiv_simple e).mp hs,⟨e⟩⟩

theorem geometric_simple_iff :
    W.toRepresentation.IsIrreducible ↔
      pulled W = (CubicProjector.line k).image ∨ pulled W = (CubicProjector.plane k).image :=
  (CubicProjector.equiv_simple (pulled_equiv W)).trans
    (CubicProjector.simple_iff_image (pulled W))

theorem geometric_rank (hs : W.toRepresentation.IsIrreducible) :
    Module.finrank k W.toSubmodule = 1 ∨ Module.finrank k W.toSubmodule = 2 := by
  obtain ⟨P,hP,⟨e⟩⟩ := geometric_equiv W hs
  rw [e.toLinearEquiv.finrank_eq]
  exact (P.simple_iff.mp hP).imp P.line_rank P.plane_rank

end
end Level23.ArtinMotive.Geometry
