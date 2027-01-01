module
public import Level23.SplBridgeSylvester

/-! Any subgroup of the acting group is allowed. Take the average only
over its image in the finite permutation group. -/
@[expose] public section
open Module Representation Level23.ArtinMotive
open scoped Classical
namespace Level23.LineB.Corner.Piece
noncomputable section

variable {G X k : Type*} [Group G] [Field k] [CharZero k]
  [Fintype X] [DecidableEq X] {σ : G →* Equiv.Perm X}
  (P : Piece σ k) (I : Subgroup G)

abbrev fixed := Representation.invariants (P.rep.comp I.subtype)

def mean (k : Type*) [Field k] (J : Subgroup (Equiv.Perm X)) : End k (X → k) :=
  (Fintype.card J : k)⁻¹ • ∑ t : J, hZero k J.subtype t

theorem mean_proj (J : Subgroup (Equiv.Perm X)) :
    LinearMap.IsProj (hZero k J.subtype).invariants (mean k J) := by
  let _ : Invertible (Fintype.card J : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have he := Representation.isProj_averageMap (hZero k J.subtype)
  simpa only [averageMap,GroupAlgebra.average,invOf_eq_inv,map_smul,map_sum,
    asAlgebraHom_of,mean] using he

omit [CharZero k] [Fintype X] [DecidableEq X] in
theorem lift_apply (g : G) (t : I.map σ) (ht : σ g = t.val) :
    hZero k (I.map σ).subtype t = hZero k σ g := by
  apply LinearMap.ext
  intro f
  funext x
  change f ((I.map σ).subtype t⁻¹ x) = f (σ g⁻¹ x)
  rw [map_inv,map_inv,ht]
  rfl

def includeFixed : P.fixed I →ₗ[k] (X → k) :=
  P.image.subtype.comp (P.fixed I).subtype

omit [CharZero k] in
theorem fixed_ambient (x : P.fixed I) :
    P.includeFixed I x ∈ (hZero k (I.map σ).subtype).invariants := by
  intro t
  obtain ⟨g,hg,ht⟩ := Subgroup.mem_map.mp t.property
  rw [lift_apply I g t ht]
  exact congrArg Subtype.val (x.property ⟨g,hg⟩)

theorem mean_fixed (x : X → k) :
    P.op.rangeRestrict (mean k (I.map σ) x) ∈ P.fixed I := by
  intro g
  let t : I.map σ := ⟨σ g.val,Subgroup.mem_map_of_mem σ g.property⟩
  have he := (mean_proj (k := k) (I.map σ)).1 x t
  rw [lift_apply I g.val t rfl] at he
  apply Subtype.ext
  change hZero k σ g.val (P.op (mean k (I.map σ) x)) = P.op (mean k (I.map σ) x)
  exact (LinearMap.congr_fun (P.intertwines g.val).eq _).symm.trans (congrArg P.op he)

def projectFixed : (X → k) →ₗ[k] P.fixed I :=
  (P.op.rangeRestrict.comp (mean k (I.map σ))).codRestrict (P.fixed I) (P.mean_fixed I)

theorem left_inverse : (P.projectFixed I).comp (P.includeFixed I) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  change P.op (mean k (I.map σ) (P.includeFixed I x)) = x.val.val
  rw [(mean_proj (k := k) (I.map σ)).2 _ (P.fixed_ambient I x)]
  exact fix_image P.idempotent x.val.property

theorem ambient_projector :
    (P.includeFixed I).comp (P.projectFixed I) = P.op * mean k (I.map σ) := rfl

end
end Level23.LineB.Corner.Piece
