module
public import Level23.GeoBridgeArtin

/-! On geometric points of a finite G-set, simplicity and rank transport
simultaneously to all auxiliary fields. A primitive correspondence exists
for each irreducible subspace, even with repeated constituents. -/
@[expose] public section
open Level23.ArtinMotive
namespace Level23.LineB.Corner
noncomputable section

variable {G X k K : Type*} [Group G] [Field k] [Field K]
section
variable {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V}

theorem irreducible_iff (U : Subrepresentation ρ) :
    U.toRepresentation.IsIrreducible ↔ SimplePart ρ U.toSubmodule := by
  constructor
  · intro hs
    have hu : U.toSubmodule ≠ ⊥ := by
      intro h
      apply (bot_ne_top : (⊥ : Subrepresentation U.toRepresentation) ≠ ⊤)
      apply Subrepresentation.toSubmodule_injective
      apply top_unique
      intro x _
      have hx : x.val ∈ (⊥ : Submodule k V) := h ▸ x.property
      rw [show x = 0 from Subtype.ext ((Submodule.mem_bot k).mp hx)]
      exact Submodule.zero_mem _
    let _ := Submodule.nontrivial_iff_ne_bot.mpr hu
    exact simple_realized_image U.toRepresentation U.toSubmodule.subtype
      (Submodule.subtype_injective _) (Submodule.range_subtype _) (fun _ _ => rfl)
  intro hs
  let _ := Submodule.nontrivial_iff_ne_bot.mpr hs.1
  let _ : Nontrivial (Subrepresentation U.toRepresentation) := by
    refine ⟨⊥,⊤,fun h => ?_⟩
    exact (bot_ne_top : (⊥ : Submodule k U.toSubmodule) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W hw
  let T := U.toSubmodule.subtype
  have ht : Function.Injective T := Submodule.subtype_injective _
  have hb : W.toSubmodule.map T ≤ U.toSubmodule := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have ha (g : G) : ∀ x ∈ W.toSubmodule.map T, ρ g x ∈ W.toSubmodule.map T := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,W.apply_mem_toSubmodule g hx,rfl⟩
  rcases hs.2 _ hb ha with h|h
  · exfalso
    apply hw
    apply Subrepresentation.toSubmodule_injective
    apply Submodule.map_injective_of_injective ht
    change _ = Submodule.map T ⊥
    rw [h,Submodule.map_bot]
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.map_injective_of_injective ht
  change _ = Submodule.map T ⊤
  rw [h,Submodule.map_top,Submodule.range_subtype]

end

variable [Fintype X] [DecidableEq X] {σ : G →* Equiv.Perm X}

theorem primitive_realization [CharZero k] (U : Subrepresentation (hZero k σ))
    (h : U.toRepresentation.IsIrreducible) :
    ∃ P : Piece σ k, P.part = U ∧ P.Simple := by
  obtain ⟨T,ht,hr,hc⟩ := Descent.finite_image_splitting U
  let P : Piece σ k := ⟨LinearMap.toMatrixAlgEquiv' T,ht.map LinearMap.toMatrixAlgEquiv',
    fun g => (hc g).map LinearMap.toMatrixAlgEquiv'⟩
  have hp : P.part = U := by
    apply Subrepresentation.toSubmodule_injective
    change LinearMap.range (Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' T)) = _
    rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv',hr]
  refine ⟨P,hp,P.part_iff.mp ?_⟩
  rw [← irreducible_iff P.part,hp]
  exact h

namespace Piece
variable (P : Piece σ k)

theorem irreducible [CharZero k] : P.rep.IsIrreducible ↔ P.Simple :=
  (irreducible_iff P.part).trans P.part_iff

theorem irreducible_extend [CharZero K] [IsAlgClosed k] (i : k →+* K) :
    (P.extend i).rep.IsIrreducible ↔ P.Simple :=
  (P.extend i).irreducible.trans (P.simple_iff_extend i)

theorem finite : (Set.range P.rep).Finite := by
  let f (s : σ.range) := P.rep (Function.surjInv σ.rangeRestrict_surjective s)
  have he : P.rep = f ∘ σ.rangeRestrict := by
    funext g
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext i
    change x.val (σ g⁻¹ i) =
      x.val (σ (Function.surjInv σ.rangeRestrict_surjective (σ.rangeRestrict g))⁻¹ i)
    have h := congrArg Subtype.val
      (Function.surjInv_eq σ.rangeRestrict_surjective (σ.rangeRestrict g))
    change σ (Function.surjInv _ _) = σ g at h
    rw [map_inv,map_inv,h]
  rw [he]
  exact (Set.finite_range f).subset (Set.range_comp_subset_range _ _)

end Piece

end
end Level23.LineB.Corner
