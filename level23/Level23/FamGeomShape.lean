module
public import Level23.MotiveSimple

/-!
# Rational choices of subrepresentations of a full permutation action

This works with any acting group and any nontrivial finite set. Every
invariant subspace is the image of one of four explicit idempotents.
In particular, the list does not depend on the characteristic-zero
coefficient field. The argument generalizes HZeroAlgebraImages.
-/
@[expose] public section
namespace Level23.ArtinMotive.FullSymmetric
noncomputable section

inductive Shape
  | none
  | all
  | constants
  | reduced

variable {Γ X : Type*} [Group Γ] [Fintype X] [Nontrivial X]
variable (σ : Γ →* Equiv.Perm X) (k : Type*) [Field k] [CharZero k]

/-- Matrices are canonical in the point basis. -/
def op (X : Type*) [Fintype X] : Shape → Module.End k (X → k)
  | .none => 0
  | .all => 1
  | .constants => 1 - projector k X
  | .reduced => projector k X

theorem idem (d : Shape) : IsIdempotentElem (op k X d) := by
  cases d
  · exact IsIdempotentElem.zero
  · exact IsIdempotentElem.one
  · exact (projector_idempotent k X).one_sub
  · exact projector_idempotent k X

omit [CharZero k] [Nontrivial X] in
theorem equivariant (d : Shape) (g : Γ) (f : X → k) :
    op k X d (hZero k σ g f) = hZero k σ g (op k X d f) := by
  cases d
  · exact (map_zero _).symm
  · rfl
  · simp only [op,LinearMap.sub_apply,Module.End.one_apply,projector_equivariant,map_sub]
  · exact projector_equivariant g f

def rational (d : Shape) : Summand σ := ⟨op ℚ X d, idem ℚ d, equivariant σ ℚ d⟩

def cut (d : Shape) : Subrepresentation (hZero k σ) where
  toSubmodule := LinearMap.range (op k X d)
  apply_mem_toSubmodule g := by
    rintro _ ⟨f,rfl⟩
    exact ⟨_,equivariant σ k d g f⟩

omit [CharZero k] [Nontrivial X] in
theorem cut_none : cut σ k .none = ⊥ :=
  Subrepresentation.toSubmodule_injective LinearMap.range_zero

omit [CharZero k] [Nontrivial X] in
theorem cut_all : cut σ k .all = ⊤ :=
  Subrepresentation.toSubmodule_injective LinearMap.range_id

theorem constants_range : LinearMap.range (op k X .constants) = LinearMap.ker (projector k X) := by
  ext f
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨v,rfl⟩
    change projector k X (v - projector k X v) = 0
    rw [map_sub,projector_fixed _ (projector_mem _),sub_self]
  · intro hf
    exact ⟨f,show f - projector k X f = f by rw [hf,sub_zero]⟩

variable {σ k}

theorem mem_constants (v : X → k) : v ∈ cut σ k .constants ↔ ∃ c : k, ∀ x, v x = c := by
  change v ∈ LinearMap.range (op k X .constants) ↔ _
  rw [constants_range,LinearMap.mem_ker,projector_kernel]

theorem mem_reduced (v : X → k) : v ∈ cut σ k .reduced ↔ v ∈ augmentation k X := by
  change v ∈ LinearMap.range (projector k X) ↔ _
  rw [projector_image]

variable (surj : Function.Surjective σ) (W : Subrepresentation (hZero k σ))

theorem contains_constants (v : X → k) (hv : v ∈ W) (hc : v ∈ cut σ k .constants)
    (hn : v ≠ 0) : cut σ k .constants ≤ W := by
  obtain ⟨c,hc⟩ := (mem_constants v).mp hc
  have hne : c ≠ 0 := fun h ↦ hn (funext fun x ↦ (hc x).trans h)
  intro w hw
  obtain ⟨d,hd⟩ := (mem_constants w).mp hw
  have he : w = (d / c) • v := by
    ext x
    simp [hd,Pi.smul_apply,hc,hne]
  rw [he]
  exact W.toSubmodule.smul_mem _ hv

include surj in
theorem constants_or_reduced : W ≤ cut σ k .constants ∨ cut σ k .reduced ≤ W := by
  classical
  by_cases h : W ≤ cut σ k .constants
  · exact Or.inl h
  right
  have hn : ∃ v ∈ W, v ∉ cut σ k .constants := by
    by_contra! hh
    exact h (fun v hv ↦ hh v hv)
  obtain ⟨v,hv,hne⟩ := hn
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hh : ∃ i j, v i ≠ v j := by
    by_contra! hcon
    exact hne ((mem_constants v).mpr ⟨_, fun x ↦ hcon x x₀⟩)
  obtain ⟨i,j,hij⟩ := hh
  obtain ⟨g,hg⟩ := surj (Equiv.swap i j)
  let x : augmentation k X :=
    ⟨v - hZero k σ g⁻¹ v,by
      simp only [mem_augmentation,Pi.sub_apply,Finset.sum_sub_distrib,sum_hZero,sub_self]⟩
  have hx : x ≠ 0 := by
    intro he
    have hz : v i - v (σ (g⁻¹)⁻¹ i) = 0 :=
      congrArg (fun y : augmentation k X ↦ y.val i) he
    rw [inv_inv,hg,Equiv.swap_apply_left] at hz
    exact hij (sub_eq_zero.mp hz)
  let T : Subrepresentation (reduced k σ) :=
    { toSubmodule := W.toSubmodule.comap (augmentation k X).subtype
      apply_mem_toSubmodule := fun u _ hu ↦ W.apply_mem_toSubmodule u hu }
  have hxT : x ∈ T := W.toSubmodule.sub_mem hv (W.apply_mem_toSubmodule g⁻¹ hv)
  have : (reduced k σ).IsIrreducible := full_symmetric_irreducible surj
  rcases IsSimpleOrder.eq_bot_or_eq_top T with hT|hT
  · rw [hT] at hxT
    exact (hx hxT).elim
  · intro y hy
    let z : augmentation k X := ⟨y,(mem_reduced _).mp hy⟩
    have hz : z ∈ T := by rw [hT]; exact Submodule.mem_top
    exact hz

include surj in
theorem subspaces : ∃ d, cut σ k d = W := by
  rcases constants_or_reduced surj W with h|h
  · by_cases hb : W = ⊥
    · exact ⟨.none,(cut_none σ k).trans hb.symm⟩
    have hw : W.toSubmodule ≠ ⊥ := fun he ↦ hb (Subrepresentation.toSubmodule_injective he)
    obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    exact ⟨.constants, le_antisymm (contains_constants W v hv (h hv) hn) h⟩
  by_cases hp : W ≤ cut σ k .reduced
  · exact ⟨.reduced,le_antisymm h hp⟩
  have hn : ∃ v ∈ W, v ∉ cut σ k .reduced := by
    by_contra! hh
    exact hp (fun v hv ↦ hh v hv)
  obtain ⟨v,hv,hne⟩ := hn
  have h₁ (x : X → k) : projector k X x ∈ W := h ((mem_reduced _).mpr (projector_mem _))
  have h₂ (x : X → k) : x - projector k X x ∈ cut σ k .constants := by
    exact (mem_constants _).mpr ⟨_,fun _ ↦ sub_sub_cancel _ _⟩
  have hc : v - projector k X v ≠ 0 := by
    intro he
    exact hne ((mem_reduced _).mpr ((sub_eq_zero.mp he).symm ▸ projector_mem v))
  have hl := contains_constants W _ (W.toSubmodule.sub_mem hv (h₁ v)) (h₂ v) hc
  refine ⟨.all,le_antisymm ?_ (by rw [cut_all]; exact le_top)⟩
  intro x _
  have hx := W.toSubmodule.add_mem (hl (h₂ x)) (h₁ x)
  rw [sub_add_cancel] at hx
  exact hx

end
end Level23.ArtinMotive.FullSymmetric
