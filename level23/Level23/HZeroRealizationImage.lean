module

public import Level23.HZeroRealization
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! A separate criterion for idempotent-complete categories. Only descent of
projectors is needed here, over the given coefficient field. Also transfer
irreducibility to the concrete image of an intertwining injection. -/
@[expose] public section
open CategoryTheory Representation
namespace Level23.LineB
noncomputable section

variable {K G V : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)

section
variable {C : Type*} [Category* C] [Preadditive C] [IsIdempotentComplete C]
  {X : C} [Simple X]

theorem simple_projector (p : X ⟶ X) (hp : p ≫ p = p) : p = 0 ∨ p = 𝟙 X := by
  obtain ⟨Y,i,e,hi,he⟩ := IsIdempotentComplete.idempotents_split X p hp
  have : Mono i := by
    constructor
    intro Z u v huv
    have hu := congrArg (fun w => w ≫ e) huv
    simpa only [Category.assoc,hi,Category.comp_id] using hu
  by_cases h : i = 0
  · left
    rw [← he,h,Limits.comp_zero]
  right
  have : IsIso i := isIso_of_mono_of_nonzero h
  apply (cancel_epi i).mp
  rw [← he,← Category.assoc,hi,Category.id_comp,Category.comp_id]

/-- Useful when only the splitting of idempotents is available in the
source category. The descent hypothesis is on actual idempotents, not a
claim that an arbitrary lift of an idempotent is itself idempotent. -/
theorem irreducible_of_projector_descent [Nontrivial V] [ρ.IsSemisimpleRepresentation]
    (T : (X ⟶ X) → IntertwiningMap ρ ρ) (h0 : T 0 = 0) (h1 : T (𝟙 X) = 1)
    (desc : ∀ p : IntertwiningMap ρ ρ, IsIdempotentElem p →
      ∃ q : X ⟶ X, q ≫ q = q ∧ T q = p) : ρ.IsIrreducible := by
  apply irreducible_of_scalar_projectors ρ
  intro p hp
  obtain ⟨q,hq,rfl⟩ := desc p hp
  rcases simple_projector q hq with h|h
  · exact ⟨0,by rw [h,h0,zero_smul]⟩
  · exact ⟨1,by rw [h,h1,one_smul]⟩

/-- Fullness and faithfulness on this one endomorphism space suffice. -/
theorem irreducible_of_end_bijective [Nontrivial V] [ρ.IsSemisimpleRepresentation]
    (T : (X ⟶ X) → IntertwiningMap ρ ρ) (h0 : T 0 = 0) (h1 : T (𝟙 X) = 1)
    (hm : ∀ q, T (q ≫ q) = T q * T q) (hb : Function.Bijective T) : ρ.IsIrreducible := by
  apply irreducible_of_projector_descent ρ T h0 h1
  intro p hp
  obtain ⟨q,hq⟩ := hb.2 p
  refine ⟨q,hb.1 ?_,hq⟩
  rw [hm,hq,hp.eq]

end

/-- This conclusion has the shape of the subspace condition used for
the weight part of a cohomological realization. The ambient action need
only agree with the given representation on the image. -/
theorem simple_realized_image [Nontrivial V] [ρ.IsIrreducible]
    {H : Type*} [AddCommGroup H] [Module K H]
    {act : G → H →ₗ[K] H} {U : Submodule K H}
    (j : V →ₗ[K] H) (hj : Function.Injective j) (hr : j.range = U)
    (he : ∀ g x, j (ρ g x) = act g (j x)) :
    U ≠ ⊥ ∧ ∀ W : Submodule K H, W ≤ U →
      (∀ g, ∀ x ∈ W, act g x ∈ W) → W = ⊥ ∨ W = U := by
  subst U
  constructor
  · intro h
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    apply hv
    apply hj
    rw [LinearMap.range_eq_bot.mp h]
    rfl
  · intro W hw hs
    let B : Subrepresentation ρ :=
      { toSubmodule := W.comap j
        apply_mem_toSubmodule := by
          intro g v hv
          change j (ρ g v) ∈ W
          rw [he]
          exact hs g _ hv }
    rcases eq_bot_or_eq_top B with hb|hb
    · left
      apply bot_unique
      intro y hy
      obtain ⟨v,rfl⟩ := hw hy
      have hv : v ∈ B := hy
      rw [hb] at hv
      have hv0 : v = 0 := (Submodule.mem_bot K).mp hv
      rw [hv0,map_zero]
      exact Submodule.zero_mem _
    right
    refine le_antisymm hw ?_
    rintro y ⟨v,rfl⟩
    exact (show v ∈ B by rw [hb]; exact Submodule.mem_top)

end
end Level23.LineB
