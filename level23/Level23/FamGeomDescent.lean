module
public import Level23.FamGeomShape

/-!
# Uniqueness and descent for arbitrary full symmetric permutation modules

Every equivariant idempotent over a characteristic-zero field comes
from a unique rational correspondence. This gives a concrete descent
statement for Line B, without a fullness or nilpotence assumption.
-/
@[expose] public section
namespace Level23.ArtinMotive.FullSymmetric
noncomputable section
open scoped Classical

variable {Γ X : Type*} [Group Γ] [Fintype X] [Nontrivial X]
variable {σ : Γ →* Equiv.Perm X} {k : Type*} [Field k] [CharZero k]

section Central
variable (surj : Function.Surjective σ) (T : Module.End k (X → k))
    (hT : ∀ g f, T (hZero k σ g f) = hZero k σ g (T f))

include surj hT

omit [Fintype X] [CharZero k] [Nontrivial X] in
theorem maps_constants (a : k) (i j : X) : T (fun _ ↦ a) i = T (fun _ ↦ a) j := by
  obtain ⟨g,hg⟩ := surj (Equiv.swap i j)
  have he := congrFun (hT g⁻¹ (fun _ ↦ a)) i
  rw [hZero_apply, inv_inv, hg, Equiv.swap_apply_left] at he
  exact he

omit [CharZero k] [Nontrivial X] in
theorem maps_difference (i j : X) :
    T (difference k i j).val ∈ augmentation k X := by
  let f : X → k := fun x ↦ if x = i then 1 else 0
  obtain ⟨g,hg⟩ := surj (Equiv.swap i j)
  have he : (difference k i j).val = f - hZero k σ g⁻¹ f := by
    ext x
    have h : Equiv.swap i j x = i ↔ x = j := by
      simpa using (Equiv.swap i j).injective.eq_iff (a := x) (b := j)
    simp only [difference_apply, Pi.sub_apply, hZero_apply, inv_inv, hg, f, h]
  rw [he,map_sub,hT,mem_augmentation]
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,sum_hZero,sub_self]

omit [CharZero k] in
theorem maps_reduced (x : augmentation k X) : T x.val ∈ augmentation k X := by
  obtain ⟨j⟩ := (inferInstance : Nonempty X)
  rw [← basis_expansion j x]
  change T ((augmentation k X).subtype _) ∈ _
  rw [map_sum,map_sum]
  refine Submodule.sum_mem _ (fun i _ ↦ ?_)
  rw [map_smul,map_smul]
  exact Submodule.smul_mem _ _ (maps_difference surj T hT i j)

theorem central_reduced : T * projector k X = projector k X * T := by
  apply LinearMap.ext
  intro f
  let c := (∑ x, f x) / (Fintype.card X : k)
  have hd : f = projector k X f + (fun _ ↦ c) := by
    ext x
    exact (sub_add_cancel _ _).symm
  have he : projector k X (T (fun _ ↦ c)) = 0 := by
    obtain ⟨j⟩ := (inferInstance : Nonempty X)
    exact (projector_kernel _ _ _).mpr ⟨_, fun i ↦ maps_constants surj T hT c i j⟩
  have hp := projector_fixed _ (maps_reduced surj T hT ⟨_,projector_mem f⟩)
  change T (projector k X f) = projector k X (T f)
  conv_rhs => rw [hd,map_add,map_add,he,add_zero]
  exact hp.symm

theorem central (d : Shape) : T * op k X d = op k X d * T := by
  cases d <;> simp [op,mul_sub,sub_mul,central_reduced surj T hT]

theorem unique_on_image (ht : IsIdempotentElem T) (d : Shape)
    (hr : LinearMap.range T = LinearMap.range (op k X d)) :
    T = op k X d := by
  have left : T * op k X d = op k X d := by
    apply LinearMap.ext
    intro f
    apply (LinearMap.IsIdempotentElem.mem_range_iff ht).mp
    rw [hr]
    exact ⟨f,rfl⟩
  have right : op k X d * T = T := by
    apply LinearMap.ext
    intro f
    apply (LinearMap.IsIdempotentElem.mem_range_iff (idem k d)).mp
    rw [← hr]
    exact ⟨f,rfl⟩
  exact right.symm.trans ((central surj T hT d).symm.trans left)

theorem classify (ht : IsIdempotentElem T) : ∃ d, T = op k X d := by
  let W : Subrepresentation (hZero k σ) :=
    { toSubmodule := LinearMap.range T
      apply_mem_toSubmodule := by
        rintro g _ ⟨f,rfl⟩
        exact ⟨_,hT g f⟩ }
  obtain ⟨d,h⟩ := subspaces surj W
  exact ⟨d,unique_on_image surj T hT ht d (congrArg Subrepresentation.toSubmodule h.symm)⟩

end Central

/-- Scalar extension in the point basis. -/
def scalar (k : Type*) [Field k] [CharZero k] (T : Module.End ℚ (X → ℚ)) :
    Module.End k (X → k) :=
  Matrix.toLin' ((LinearMap.toMatrix' T).map (algebraMap ℚ k))

omit [Nontrivial X] in
theorem scalar_injective : Function.Injective (scalar (X := X) k) := by
  intro T U h
  apply LinearMap.toMatrix'.injective
  ext i j
  apply (algebraMap ℚ k).injective
  exact congrArg (fun A : Matrix X X k ↦ A i j) (Matrix.toLin'.injective h)

omit [Nontrivial X] in
theorem scalar_op (d : Shape) : scalar k (op ℚ X d) = op k X d := by
  suffices hh : (LinearMap.toMatrix' (op ℚ X d)).map (algebraMap ℚ k) =
      LinearMap.toMatrix' (op k X d) by
    rw [scalar,hh,Matrix.toLin'_toMatrix']
  ext x y
  cases d <;> simp [op,Matrix.map_apply,LinearMap.toMatrix'_apply,LinearMap.sub_apply,
    Module.End.one_apply,Pi.sub_apply,projector_apply,Pi.single_apply,Matrix.one_apply]
  split <;> simp

omit [Fintype X] [Nontrivial X] in
theorem summand_ext {P Q : Summand σ} (h : P.operator = Q.operator) : P = Q := by
  cases P; cases Q; cases h; rfl

variable (surj : Function.Surjective σ)
include surj

/-- No centrality or irreducibility hypothesis is needed on the idempotent. -/
theorem descent (T : Module.End k (X → k))
    (hT : ∀ g f, T (hZero k σ g f) = hZero k σ g (T f))
    (ht : IsIdempotentElem T) :
    ∃! P : Summand σ, scalar k P.operator = T := by
  obtain ⟨d,rfl⟩ := classify surj T hT ht
  exact ⟨rational σ d,scalar_op d,fun Q hQ ↦
    summand_ext (scalar_injective (hQ.trans (scalar_op d).symm))⟩

theorem rational_classify (P : Summand σ) : ∃ d, P = rational σ d := by
  obtain ⟨d,he⟩ := classify surj P.operator P.equivariant P.idem
  exact ⟨d,summand_ext he⟩

theorem range_injective (k : Type*) [Field k] [CharZero k] :
    Function.Injective (fun P : Summand σ ↦ LinearMap.range (scalar k P.operator)) := by
  intro P Q
  obtain ⟨d,rfl⟩ := rational_classify surj P
  obtain ⟨e,rfl⟩ := rational_classify surj Q
  change LinearMap.range (scalar k (op ℚ X d)) = LinearMap.range (scalar k (op ℚ X e)) → _
  rw [scalar_op,scalar_op]
  intro hr
  apply summand_ext
  apply (scalar_injective (k := k))
  change scalar k (op ℚ X d) = scalar k (op ℚ X e)
  rw [scalar_op,scalar_op]
  exact unique_on_image surj _ (equivariant σ k d) (idem k d) e hr

/-- Stronger geometric form: every invariant subspace determines one
rational projector, including the zero and full subspaces. -/
theorem subspace_descent (W : Subrepresentation (hZero k σ)) :
    ∃! P : Summand σ, LinearMap.range (scalar k P.operator) = W.toSubmodule := by
  obtain ⟨d,rfl⟩ := subspaces surj W
  have h : LinearMap.range (scalar k (rational σ d).operator) = (cut σ k d).toSubmodule :=
    congrArg LinearMap.range (scalar_op d)
  exact ⟨rational σ d,h,fun _ hh ↦ range_injective surj k (hh.trans h.symm)⟩

end
end Level23.ArtinMotive.FullSymmetric
