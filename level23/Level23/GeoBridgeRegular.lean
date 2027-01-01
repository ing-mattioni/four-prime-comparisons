module
public import Level23.GeoBridgeAnalytic

/-! Any irreducible representation with finite image over an algebraically
closed field of characteristic zero arises from a number-field projector on
the finite regular G-set of its image. This is purely algebraic. -/
@[expose] public section
open Level23.ArtinMotive
open scoped Classical
namespace Level23.LineB.Corner
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)

abbrev GroupImage := ρ.toHomUnits.range

def regular : G →* Equiv.Perm (GroupImage ρ) :=
  (MulAction.toPermHom (GroupImage ρ) (GroupImage ρ)).comp ρ.toHomUnits.rangeRestrict

theorem finite_group_image (h : (Set.range ρ).Finite) : Finite (GroupImage ρ) := by
  let f : GroupImage ρ → Set.range ρ := fun g =>
    ⟨g.val.val,by obtain ⟨g,x,hx⟩ := g; exact ⟨x,congrArg Units.val hx⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Units.ext (congrArg Subtype.val he))
  let _ := h.fintype
  exact Finite.of_injective f hf

def coefficient (l : Module.Dual K V) : Representation.IntertwiningMap ρ (hZero K (regular ρ)) where
  toLinearMap :=
    { toFun := fun v h => l ((h⁻¹ : GroupImage ρ).val.val v)
      map_add' := by intro x y; funext h; simp
      map_smul' := by intro c x; funext h; simp }
  isIntertwining' g := by
    ext x h
    change l ((h⁻¹ : GroupImage ρ).val.val (ρ g x)) =
      l (((ρ.toHomUnits.rangeRestrict g⁻¹ * h)⁻¹ : GroupImage ρ).val.val x)
    rw [map_inv,mul_inv_rev,inv_inv]
    rfl

theorem regular_embedding [ρ.IsIrreducible] [Nontrivial V] :
    ∃ U : Subrepresentation (hZero K (regular ρ)), Nonempty (ρ.Equiv U.toRepresentation) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K hv
  let T := coefficient ρ l
  have hn : T ≠ 0 := by
    intro h
    have h' : T v 1 = 0 := by rw [h]; rfl
    change l (((1 : GroupImage ρ)⁻¹).val.val v) = 0 at h'
    rw [inv_one] at h'
    exact hl h'
  have ht := (Representation.IsIrreducible.injective_or_eq_zero T).resolve_right hn
  let e : V ≃ₗ[K] T.range.toSubmodule := LinearEquiv.ofInjective T.toLinearMap ht
  exact ⟨T.range,⟨.mk e (fun g => LinearMap.ext (fun x =>
    Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ T g x)))⟩⟩


theorem regular_descent [CharZero K] [IsAlgClosed K] [ρ.IsIrreducible] [Nontrivial V]
    (h : (Set.range ρ).Finite) :
    letI : Finite (GroupImage ρ) := finite_group_image ρ h
    letI : Fintype (GroupImage ρ) := Fintype.ofFinite _
    ∃ (E : IntermediateField ℚ Qbar) (_ : NumberField E) (P : Piece (regular ρ) E)
      (i : E →+* K), Nonempty (ρ.Equiv (P.extend i).rep) ∧
        (P.extend (algebraMap E Qbar)).Simple ∧
        (∃! c : Orbit (regular ρ) → E, realize (regular ρ) c = P.p) ∧
        Module.finrank K V = P.degree := by
  let _ : Finite (GroupImage ρ) := finite_group_image ρ h
  let _ : Fintype (GroupImage ρ) := Fintype.ofFinite _
  let j := (IsAlgClosed.lift : Qbar →ₐ[ℚ] K).toRingHom
  obtain ⟨U,⟨e⟩⟩ := regular_embedding ρ
  obtain ⟨Q,⟨d⟩,hd,_,hr⟩ := realization j U
  have hq := hd.mp ((equiv_iff e).mp inferInstance)
  obtain ⟨E,hE,P,rfl⟩ := Q.over_number_field
  rw [P.tower] at d
  exact ⟨E,hE,P,j.comp (algebraMap E Qbar),⟨e.trans d⟩,hq,full _ P.p P.equivariant,
    e.toLinearEquiv.finrank_eq.trans (hr.trans (P.rank_extend _))⟩

end
end Level23.LineB.Corner
