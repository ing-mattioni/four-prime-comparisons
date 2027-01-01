module
public import Level23.HZeroProjectors

/-!
# Every invariant subspace of the cubic permutation representation

In the three-point action, a nonconstant member of an invariant subspace
gives a nonzero trace-zero member by subtraction of a translate. Simplicity
of the trace kernel then gives the entire plane. Thus every subrepresentation
is the image of a unique equivariant projector, without assuming splitting.
-/

@[expose] public section

namespace Level23.ArtinMotive.CubicProjector
noncomputable section

open Artin CubicField
local notation "Ω" => Points F
local notation "σ" => pointsAction F

variable {k : Type*} [Field k]

def null (k : Type*) [Field k] : CubicProjector k where
  op := 0
  idem := by rw [isIdempotentElem_iff,zero_mul]
  equivariant _ _ := (map_zero _).symm

def full (k : Type*) [Field k] : CubicProjector k where
  op := 1
  idem := by rw [isIdempotentElem_iff,one_mul]
  equivariant _ _ := rfl

theorem null_image (k : Type*) [Field k] : (null k).image = ⊥ :=
  Subrepresentation.toSubmodule_injective LinearMap.range_zero

theorem full_image (k : Type*) [Field k] : (full k).image = ⊤ :=
  Subrepresentation.toSubmodule_injective LinearMap.range_id

theorem op_injective : Function.Injective (op : CubicProjector k → _) := by
  rintro ⟨p,hp,ep⟩ ⟨q,hq,eq⟩ (h : p = q)
  subst q
  rfl

theorem op_absorb (P Q : CubicProjector k) (h : Q.image ≤ P.image) : P.op * Q.op = Q.op := by
  apply LinearMap.ext
  intro x
  have hx : Q.op x ∈ LinearMap.range P.op := h (show Q.op x ∈ Q.image from ⟨x,rfl⟩)
  obtain ⟨v,hv⟩ := hx
  change P.op (Q.op x) = Q.op x
  rw [← hv,P.fixed]

variable [CharZero k]

theorem commute (P Q : CubicProjector k) : P.op * Q.op = Q.op * P.op := by
  rcases P.classify with h|h|h|h <;> rcases Q.classify with t|t|t|t <;>
    simp [h,t,mul_sub,sub_mul]

/-- The subspace determines the equivariant projector uniquely. -/
theorem image_injective : Function.Injective (image : CubicProjector k → _) := by
  intro P Q he
  apply op_injective
  exact (Q.op_absorb P he.le).symm.trans ((Q.commute P).trans (P.op_absorb Q he.ge))

theorem mem_line (v : Ω → k) : v ∈ (line k).image ↔ ∃ c : k, ∀ x, v x = c := by
  change v ∈ LinearMap.range (line k).op ↔ _
  rw [(line k).line_range rfl,LinearMap.mem_ker,projector_kernel]

theorem mem_plane (v : Ω → k) : v ∈ (plane k).image ↔ v ∈ augmentation k Ω := by
  change v ∈ LinearMap.range (plane k).op ↔ _
  rw [(plane k).plane_range rfl]

variable (W : Subrepresentation (hZero k σ))

theorem contains_line (v : Ω → k) (hv : v ∈ W) (hc : v ∈ (line k).image) (hn : v ≠ 0) :
    (line k).image ≤ W := by
  obtain ⟨c,hc⟩ := (mem_line v).mp hc
  have hne : c ≠ 0 := fun h ↦ hn (funext fun x ↦ (hc x).trans h)
  intro w hw
  obtain ⟨d,hd⟩ := (mem_line w).mp hw
  have he : w = (d / c) • v := by
    ext x
    simp [hd,Pi.smul_apply,hc,hne]
  rw [he]
  exact W.toSubmodule.smul_mem _ hv

theorem line_or_plane : W ≤ (line k).image ∨ (plane k).image ≤ W := by
  classical
  by_cases h : W ≤ (line k).image
  · exact Or.inl h
  right
  have hn : ∃ v ∈ W, v ∉ (line k).image := by
    by_contra! hh
    exact h (fun v hv ↦ hh v hv)
  obtain ⟨v,hv,hne⟩ := hn
  have hh : ∃ i j, v i ≠ v j := by
    by_contra! hcon
    exact hne ((mem_line v).mpr ⟨_, fun x ↦ hcon x (points 0)⟩)
  obtain ⟨i,j,hij⟩ := hh
  obtain ⟨g,hg⟩ := points_surjective (Equiv.swap i j)
  let x : augmentation k Ω :=
    ⟨v - hZero k σ g⁻¹ v,by
      simp only [mem_augmentation,Pi.sub_apply,Finset.sum_sub_distrib,sum_hZero,sub_self]⟩
  have hx : x ≠ 0 := by
    intro he
    have hz : v i - v (σ (g⁻¹)⁻¹ i) = 0 :=
      congrArg (fun y : augmentation k Ω ↦ y.val i) he
    rw [inv_inv,hg,Equiv.swap_apply_left] at hz
    exact hij (sub_eq_zero.mp hz)
  let T : Subrepresentation (reduced k σ) :=
    { toSubmodule := W.toSubmodule.comap (augmentation k Ω).subtype
      apply_mem_toSubmodule := fun u _ hu ↦ W.apply_mem_toSubmodule u hu }
  have hxT : x ∈ T := W.toSubmodule.sub_mem hv (W.apply_mem_toSubmodule g⁻¹ hv)
  have := cubic_irreducible k
  rcases IsSimpleOrder.eq_bot_or_eq_top T with hT|hT
  · rw [hT] at hxT
    exact (hx hxT).elim
  · intro y hy
    let z : augmentation k Ω := ⟨y,(mem_plane _).mp hy⟩
    have hz : z ∈ T := by rw [hT]; exact Submodule.mem_top
    exact hz

theorem subspaces :
    W = ⊥ ∨ W = ⊤ ∨ W = (line k).image ∨ W = (plane k).image := by
  rcases line_or_plane W with h|h
  · by_cases hb : W = ⊥
    · exact Or.inl hb
    have hw : W.toSubmodule ≠ ⊥ := fun he ↦ hb (Subrepresentation.toSubmodule_injective he)
    obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    exact Or.inr (Or.inr (Or.inl (le_antisymm h (contains_line W v hv (h hv) hn))))
  by_cases hp : W ≤ (plane k).image
  · exact Or.inr (Or.inr (Or.inr (le_antisymm hp h)))
  have hn : ∃ v ∈ W, v ∉ (plane k).image := by
    by_contra! hh
    exact hp (fun v hv ↦ hh v hv)
  obtain ⟨v,hv,hne⟩ := hn
  have h₁ (x : Ω → k) : projector k Ω x ∈ W := h ((mem_plane _).mpr (projector_mem _))
  have h₂ (x : Ω → k) : x - projector k Ω x ∈ (line k).image := by
    exact (mem_line _).mpr ⟨_,fun _ ↦ sub_sub_cancel _ _⟩
  have hc : v - projector k Ω v ≠ 0 := by
    intro he
    exact hne ((mem_plane _).mpr ((sub_eq_zero.mp he).symm ▸ projector_mem v))
  have hl := contains_line W _ (W.toSubmodule.sub_mem hv (h₁ v)) (h₂ v) hc
  right; left
  apply top_unique
  intro x _
  have hx := W.toSubmodule.add_mem (hl (h₂ x)) (h₁ x)
  rw [sub_add_cancel] at hx
  exact hx

/-- No invariant subspace is missed by quantifying over equivariant projectors. -/
theorem unique_projector : ∃! P : CubicProjector k, P.image = W := by
  suffices hh : ∃ P : CubicProjector k, P.image = W by
    obtain ⟨P,hP⟩ := hh
    exact ⟨P,hP,fun _ h ↦ image_injective (h.trans hP.symm)⟩
  rcases subspaces W with h|h|h|h
  · exact ⟨null k,(null_image k).trans h.symm⟩
  · exact ⟨full k,(full_image k).trans h.symm⟩
  · exact ⟨line k,h.symm⟩
  · exact ⟨plane k,h.symm⟩

theorem simple_iff_image : W.toRepresentation.IsIrreducible ↔
    W = (line k).image ∨ W = (plane k).image := by
  constructor
  · obtain ⟨P,rfl,_⟩ := unique_projector W
    intro hs
    rcases P.simple_iff.mp hs with h|h
    · left; exact congrArg image (op_injective h)
    · right; exact congrArg image (op_injective h)
  · rintro (rfl|rfl)
    · exact line_simple k
    · exact plane_simple k

end
end Level23.ArtinMotive.CubicProjector
