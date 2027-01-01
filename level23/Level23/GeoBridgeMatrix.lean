module
public import Level23.GeoBridgeReal

/-! A concrete matrix presentation of every Artin summand. In the
conditional analytic interface this removes the need to supply a matrix
model and its intertwiner as additional hypotheses. -/
@[expose] public section
open Matrix Level23.ArtinMotive
namespace Level23.LineB.Corner.Piece
noncomputable section

variable {G X k : Type*} [Group G] [Field k]
  [Fintype X] [DecidableEq X] {σ : G →* Equiv.Perm X} (P : Piece σ k)

abbrev degree : ℕ := Module.finrank k P.image

def coordinates : P.image ≃ₗ[k] (Fin P.degree → k) :=
  (Module.finBasis k P.image).equivFun

def embed : (Fin P.degree → k) →ₗ[k] (X → k) :=
  P.image.subtype.comp P.coordinates.symm.toLinearMap

def matrix : G →* GL (Fin P.degree) k :=
  MonoidHom.toHomUnits (LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp
    ((P.coordinates.conjAlgEquiv k).toMonoidHom.comp P.rep))

theorem injective : Function.Injective P.embed :=
  P.image.subtype_injective.comp P.coordinates.symm.injective

theorem range : LinearMap.range P.embed = P.image := by
  rw [embed,LinearMap.range_comp,LinearMap.range_eq_top.mpr P.coordinates.symm.surjective,
    Submodule.map_top,Submodule.range_subtype]

theorem matrix_apply (g : G) (x : Fin P.degree → k) :
    (P.matrix g).val *ᵥ x = P.coordinates (P.rep g (P.coordinates.symm x)) := by
  have he : Matrix.toLinAlgEquiv' (P.matrix g).val = P.coordinates.conjAlgEquiv k (P.rep g) :=
    Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _
  exact LinearMap.congr_fun he x

theorem matrix_equivariant (g : G) (x : Fin P.degree → k) :
    P.embed ((P.matrix g).val *ᵥ x) = hZero k σ g (P.embed x) := by
  rw [P.matrix_apply]
  change (P.coordinates.symm (P.coordinates _)).val = _
  rw [P.coordinates.symm_apply_apply]
  rfl

theorem matrix_simple [CharZero k] (h : P.Simple) :
    0 < P.degree ∧ ∀ W : Submodule k (Fin P.degree → k),
      (∀ g, ∀ x ∈ W, (P.matrix g).val *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤ :=
  irreducible_of_part (P.part_iff.mpr h) P.matrix P.embed P.injective P.range P.matrix_equivariant

end
end Level23.LineB.Corner.Piece
