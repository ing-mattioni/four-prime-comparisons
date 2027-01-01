module
public import Level23.FamGeomDescent
public import Level23.HZeroProjectors

/-! Simplicity and rational descent for a full symmetric Galois set. -/
@[expose] public section
open Level23.Artin
namespace Level23.ArtinMotive.FullSymmetric
noncomputable section

variable {X : Type*} [Fintype X] [Nontrivial X] (σ : Absolute →* Equiv.Perm X)
    (k : Type*) [Field k] [CharZero k]

def trivialEquiv : (cut σ k .constants).toRepresentation.Equiv
    (Representation.trivial k Absolute k) := by
  let i := Classical.arbitrary X
  have hc (x : (cut σ k .constants).toSubmodule) (j : X) : x.val i = x.val j := by
    obtain ⟨_,h⟩ := (mem_constants _).mp x.property
    exact (h i).trans (h j).symm
  let e : (cut σ k .constants).toSubmodule ≃ₗ[k] k :=
    { toFun := fun x ↦ x.val i
      invFun := fun c ↦ ⟨fun _ ↦ c, (mem_constants _).mpr ⟨c,fun _ ↦ rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (funext fun j ↦ hc x j)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact .mk e fun g ↦ LinearMap.ext (fun x ↦ (hc x (σ g⁻¹ i)).symm)

def reducedEquiv : (cut σ k .reduced).toRepresentation.Equiv (reduced k σ) :=
  .mk (LinearEquiv.ofEq _ _ (projector_image k X)) (fun _ ↦ LinearMap.ext (fun _ ↦ Subtype.ext rfl))

omit [CharZero k] [Nontrivial X] in
theorem not_none : ¬ (cut σ k .none).toRepresentation.IsIrreducible := by
  intro hs
  have hb : ∀ x : (cut σ k .none).toSubmodule, x = 0 := by
    intro x
    exact Subtype.ext ((show LinearMap.range (0 : Module.End k (X → k)) = ⊥ from
      LinearMap.range_zero).le x.property)
  apply (bot_ne_top : (⊥ : Subrepresentation (cut σ k .none).toRepresentation) ≠ ⊤)
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro x _
  exact hb x

theorem not_all : ¬ (cut σ k .all).toRepresentation.IsIrreducible := by
  have hi (f : X → k) : f ∈ (cut σ k .all).toSubmodule := ⟨f,rfl⟩
  let W : Subrepresentation (cut σ k .all).toRepresentation :=
    { toSubmodule := (augmentation k X).comap (cut σ k .all).toSubmodule.subtype
      apply_mem_toSubmodule := fun g x hx ↦ show hZero k σ g x.val ∈ augmentation k X from by
        rw [mem_augmentation,sum_hZero]
        exact hx }
  intro hs
  rcases IsSimpleOrder.eq_bot_or_eq_top W with hw|hw
  · classical
    obtain ⟨i,j,hij⟩ := exists_pair_ne X
    let x := difference k i j
    have hx : (⟨x.val,hi x.val⟩ : (cut σ k .all).toSubmodule) ∈ W.toSubmodule := x.property
    rw [hw] at hx
    have he : (⟨x.val,hi x.val⟩ : (cut σ k .all).toSubmodule) = 0 := hx
    have hz : x.val = 0 := congrArg (fun y : (cut σ k .all).toSubmodule ↦ y.val) he
    exact difference_ne i j hij (Subtype.ext hz)
  · have hx : (⟨fun _ ↦ (1:k),hi _⟩ : (cut σ k .all).toSubmodule) ∈ W.toSubmodule := by
      rw [hw]
      exact Submodule.mem_top
    have he : (fun _ : X ↦ (1:k)) ∈ augmentation k X := hx
    rw [mem_augmentation,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at he
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) he

variable {σ} (surj : Function.Surjective σ)

include surj in
theorem simple_iff (d : Shape) : (cut σ k d).toRepresentation.IsIrreducible ↔
    d = .constants ∨ d = .reduced := by
  constructor
  · intro hs
    cases d
    · exact (not_none σ k hs).elim
    · exact (not_all σ k hs).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact (CubicProjector.equiv_simple (trivialEquiv σ k)).mpr (CubicProjector.trivial_simple k)
    · exact (CubicProjector.equiv_simple (reducedEquiv σ k)).mpr
        (full_symmetric_irreducible surj)

/-- The actual image of the matrix after scalar extension. -/
def realize (P : Summand σ) (hσ : Function.Surjective σ) : Subrepresentation (hZero k σ) where
  toSubmodule := LinearMap.range (scalar k P.operator)
  apply_mem_toSubmodule := by
    obtain ⟨d,rfl⟩ := rational_classify hσ P
    change ∀ g, ∀ ⦃x⦄, x ∈ LinearMap.range (scalar k (op ℚ X d)) →
      hZero k σ g x ∈ LinearMap.range (scalar k (op ℚ X d))
    rw [scalar_op]
    exact (cut σ k d).apply_mem_toSubmodule

theorem realize_rational (d : Shape) :
    realize k (rational σ d) surj = cut σ k d :=
  Subrepresentation.toSubmodule_injective (congrArg LinearMap.range (scalar_op d))

theorem independence (P : Summand σ) (K : Type*) [Field K] [CharZero K] :
    (realize k P surj).toRepresentation.IsIrreducible ↔
      (realize K P surj).toRepresentation.IsIrreducible := by
  obtain ⟨d,rfl⟩ := rational_classify surj P
  rw [realize_rational,realize_rational,simple_iff k surj,simple_iff K surj]

end
end Level23.ArtinMotive.FullSymmetric
