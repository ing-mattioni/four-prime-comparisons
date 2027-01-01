module
public import Level23.MonomialBasis
public import Mathlib.RepresentationTheory.Irreducible

/-! A sufficient condition for simplicity in arbitrary rank. Diagonal elements
in the kernel of the permutation action separate pairs of coordinate lines.
No semisimplicity assumption or division by the group order is needed. -/
@[expose] public section
open Representation
namespace Level23.Monomial.Chart
noncomputable section
variable {G k ι : Type*} [Group G] [Field k] {H : Subgroup G}
  (D : Chart H ι) (χ : H →* k) [Fintype ι]

def Separates : Prop :=
  ∀ i j : ι, i ≠ j → ∃ (g : G) (h : ι → H),
    (∀ a, g * D.r a = D.r a * (h a).val) ∧ χ (h i) ≠ χ (h j)

theorem diagonal (g : G) (h : ι → H) (hg : ∀ a, g * D.r a = D.r a * (h a).val)
    (v : ι → k) (i : ι) : D.model χ g v i = χ (h i) * v i := by
  let L : Module.End k (ι → k) :=
    { toFun := fun w j => χ (h j) * w j
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  have he : D.model χ g = L := by
    classical
    apply (Pi.basisFun k ι).ext
    intro a
    change D.action χ g (Pi.basisFun k ι a) = _
    rw [D.action_basis, hg, D.col_mul]
    ext t
    by_cases ht : t = a
    · subst t; simp [L]
    · simp [L, Pi.basisFun_apply, ht]
  rw [he]
  rfl

theorem irreducible (hs : D.Separates χ) : (D.model χ).IsIrreducible := by
  classical
  have : Nonempty ι := ⟨D.idx 1⟩
  have : Nontrivial (Subrepresentation (D.model χ)) := by
    refine ⟨⊥, ⊤, fun h ↦ ?_⟩
    exact (bot_ne_top : (⊥ : Submodule k (ι → k)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  have hb : W.toSubmodule ≠ ⊥ := fun h ↦ hW (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv0 (funext h)
  have cut (s : Finset ι) : ∃ w ∈ W.toSubmodule, w i ≠ 0 ∧ ∀ j ∈ s, j ≠ i → w j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, hi, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨w, hw, hiw, hz⟩ := ih
      by_cases hj : j = i
      · subst j
        exact ⟨w, hw, hiw, fun t ht hti ↦ hz t ((Finset.mem_insert.mp ht).resolve_left hti) hti⟩
      obtain ⟨g,f,hg,hd⟩ := hs i j (Ne.symm hj)
      refine ⟨_, W.toSubmodule.sub_mem (W.apply_mem_toSubmodule g hw)
        (W.toSubmodule.smul_mem (χ (f j)) hw), ?_, ?_⟩
      · rw [Pi.sub_apply, D.diagonal χ g f hg, Pi.smul_apply, smul_eq_mul, ← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr hd) hiw
      · intro t ht hti
        rw [Pi.sub_apply, D.diagonal χ g f hg, Pi.smul_apply, smul_eq_mul]
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rw [sub_self]
        · rw [hz t ht' hti, mul_zero, mul_zero, sub_self]
  obtain ⟨w, hw, hiw, hz⟩ := cut Finset.univ
  have hbi : Pi.basisFun k ι i ∈ W.toSubmodule := by
    have he : (w i)⁻¹ • w = Pi.basisFun k ι i := by
      ext t
      by_cases ht : t = i
      · subst t; simp [hiw]
      · simp [hz t (Finset.mem_univ _) ht, Pi.basisFun_apply, ht]
    exact he ▸ W.toSubmodule.smul_mem (w i)⁻¹ hw
  have hbj (j : ι) : Pi.basisFun k ι j ∈ W.toSubmodule := by
    have hm := W.apply_mem_toSubmodule (D.r j * (D.r i)⁻¹) hbi
    rw [← D.col_rep χ i, D.model_col, inv_mul_cancel_right, D.col_rep] at hm
    exact hm
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro u _
  rw [← (Pi.basisFun k ι).sum_repr u]
  exact W.toSubmodule.sum_mem fun j _ => W.toSubmodule.smul_mem _ (hbj j)

end
end Level23.Monomial.Chart
