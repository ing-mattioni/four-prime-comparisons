module

public import Level23.MotivePermutation

/-!
For any finite permutation action with image the full symmetric group,
the reduced Artin representation is irreducible in every characteristic-zero
coefficient field. The argument uses the differences of two geometric points.
-/

@[expose] public section

namespace Level23.ArtinMotive
noncomputable section

variable {X Γ k : Type*} [Fintype X] [Group Γ] [Field k]
variable [DecidableEq X]

/-- Difference of two point masses on a finite set. -/
def difference (k : Type*) [Field k] (i j : X) : augmentation k X :=
  ⟨fun x ↦ (if x = i then 1 else 0) - (if x = j then 1 else 0), by
    simp [mem_augmentation, Finset.sum_sub_distrib]⟩

theorem difference_apply (i j x : X) :
    (difference k i j).val x =
      (if x = i then 1 else 0) - (if x = j then 1 else 0) := rfl

theorem difference_ne (i j : X) (h : i ≠ j) : difference k i j ≠ 0 := by
  intro he
  have he' := congrArg (fun v : augmentation k X ↦ v.val i) he
  simp [difference_apply, h] at he'

theorem basis_expansion (j : X) (v : augmentation k X) :
    ∑ i, v.val i • difference k i j = v := by
  apply Subtype.ext
  change (augmentation k X).subtype _ = v.val
  rw [map_sum]
  ext x
  simp only [Finset.sum_apply, map_smul, Submodule.subtype_apply, Pi.smul_apply,
    difference_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, show ∑ i, v.val i = 0 from v.property, zero_mul, sub_zero]
  simp

variable {σ : Γ →* Equiv.Perm X}

theorem difference_action (g : Γ) (i j : X) :
    reduced k σ g (difference k i j) = difference k (σ g i) (σ g j) := by
  apply Subtype.ext
  ext x
  have h (u : X) : σ g⁻¹ x = u ↔ x = σ g u := by
    rw [map_inv]
    exact (σ g).symm_apply_eq
  simp only [reduced_apply, difference_apply, h]

/-- A transposition extracts a multiple of the corresponding root. -/
theorem sub_swap (v : augmentation k X) (i j : X) (g : Γ) (hg : σ g = Equiv.swap i j) :
    v - reduced k σ g⁻¹ v = (v.val i - v.val j) • difference k i j := by
  apply Subtype.ext
  ext x
  change v.val x - (reduced k σ g⁻¹ v).val x =
    (v.val i - v.val j) * (difference k i j).val x
  rw [reduced_apply, inv_inv, hg, difference_apply]
  by_cases h : i = j
  · subst j
    simp
  by_cases hxi : x = i
  · subst x
    simp [h]
  by_cases hxj : x = j
  · subst x
    simp [hxi]
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi, hxj]

omit [DecidableEq X] in
private theorem nonconstant [CharZero k] [Nonempty X] (v : augmentation k X) (hv : v ≠ 0) :
    ∃ i j, v.val i ≠ v.val j := by
  by_contra! h
  obtain ⟨j⟩ := ‹Nonempty X›
  have hh : projector k X v.val = 0 :=
    (projector_kernel k X v.val).mpr ⟨v.val j, fun i ↦ h i j⟩
  rw [projector_fixed v.val v.property] at hh
  exact hv (Subtype.ext hh)

omit [DecidableEq X] in
/-- Absolute irreducibility for full permutation image. -/
theorem full_symmetric_irreducible [Nontrivial X] [CharZero k]
    (hs : Function.Surjective σ) : (reduced k σ).IsIrreducible := by
  classical
  have : Nontrivial (augmentation k X) := by
    obtain ⟨i,j,h⟩ := exists_pair_ne X
    exact ⟨difference k i j, 0, difference_ne i j h⟩
  have : Nontrivial (Subrepresentation (reduced k σ)) := by
    refine ⟨⊥, ⊤, fun h ↦ ?_⟩
    exact (bot_ne_top : (⊥ : Submodule k (augmentation k X)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  have hb : W.toSubmodule ≠ ⊥ := fun h ↦ hW (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨i,j,hij⟩ := nonconstant v hv0
  have hne : i ≠ j := fun h ↦ hij (by rw [h])
  obtain ⟨g,hg⟩ := hs (Equiv.swap i j)
  have he : difference k i j ∈ W.toSubmodule := by
    have hh := W.toSubmodule.sub_mem hv (W.apply_mem_toSubmodule g⁻¹ hv)
    rw [sub_swap v i j g hg] at hh
    simpa [smul_smul, sub_ne_zero.mpr hij] using W.toSubmodule.smul_mem (v.val i - v.val j)⁻¹ hh
  have hgen (x : X) : difference k x j ∈ W.toSubmodule := by
    by_cases h : x = j
    · have hzero : difference k x j = 0 := by
        apply Subtype.ext
        ext t
        simp [difference_apply, h]
      rw [hzero]
      exact W.toSubmodule.zero_mem
    obtain ⟨u,hu⟩ := hs (Equiv.swap i x)
    have hh := W.apply_mem_toSubmodule u he
    rw [difference_action, hu, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne.symm (Ne.symm h)] at hh
    exact hh
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro w _
  rw [← basis_expansion j w]
  exact Submodule.sum_mem _ (fun x _ ↦ W.toSubmodule.smul_mem _ (hgen x))

end
end Level23.ArtinMotive
