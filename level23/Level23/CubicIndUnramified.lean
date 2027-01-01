module
public import Level23.CubicInduction
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# A cyclic cubic extension unramified at every place

For a Galois number field with a faithful action on three letters, we prove
a criterion for the relative cubic extension to be unramified. It suffices
that every element of inertia fix a letter. For the splitting field of
X³ − X − 1 this holds even at 23, where a simple root survives reduction.
-/

@[expose] public section

open NumberField IntermediateField
namespace Level23.Artin
noncomputable section

/-- An element of a subgroup of order three fixing a letter acts trivially. -/
theorem eq_one_of_fixed_letter {T : Type*} [Group T] (π : T →* S)
    (hin : Function.Injective π) (H : Subgroup T) (hH : Nat.card H = 3)
    {g : T} (hg : g ∈ H) (hfix : ∃ i, π g i = i) : g = 1 := by
  have hc := pow_card_eq_one' (x := (⟨g, hg⟩ : H))
  rw [hH] at hc
  have hp := congrArg (fun h : H ↦ π h.val) hc
  change π (g ^ 3) = π 1 at hp
  rw [map_pow, map_one] at hp
  have aux : ∀ s : S, s ^ 3 = 1 → (∃ i, s i = i) → s = 1 := by decide +kernel
  exact hin ((aux (π g) hp hfix).trans (map_one π).symm)

section General

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (E : IntermediateField ℚ L) (hd : Module.finrank E L = 3)
    (π : Gal(L/ℚ) →* S) (hin : Function.Injective π)

include hd hin in
/-- Relative inertia is trivial at a prime whose inertia elements fix letters. -/
theorem inertia_bot_of_fixed_letter (Q : Ideal (𝓞 L))
    (hfix : ∀ g ∈ Q.inertia Gal(L/ℚ), ∃ i, π g i = i) :
    Q.inertia Gal(L/E) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  let g := E.fixingSubgroupEquiv.symm σ
  have hg : g.val ∈ Q.inertia Gal(L/ℚ) := fun x ↦ hσ x
  have h1 := eq_one_of_fixed_letter π hin E.fixingSubgroup
    ((IsGalois.card_fixingSubgroup_eq_finrank E).trans hd) g.property (hfix _ hg)
  apply E.fixingSubgroupEquiv.symm.injective
  rw [map_one]
  exact Subtype.ext h1

/-- Convert the group criterion to the ramification index. -/
theorem ramificationIdx_eq_one_of_inertia_bot (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (h : Q.inertia Gal(L/E) = ⊥) : Q.ramificationIdx (𝓞 E) = 1 := by
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 E)) Q Gal(L/E),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/E)) _ Q, h, Subgroup.card_bot]

include hd hin in
/-- A faithful permutation action on three letters can certify that a relative
cubic extension is unramified at all finite and infinite places. -/
theorem unramified_of_fixed_letters
    (hfix : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∀ g ∈ Q.inertia Gal(L/ℚ), ∃ i, π g i = i) :
    Algebra.Unramified (𝓞 E) (𝓞 L) ∧ IsUnramifiedAtInfinitePlaces E L := by
  refine ⟨⟨Algebra.formallyUnramified_iff_forall.mpr ?_, inferInstance⟩,
    IsUnramifiedAtInfinitePlaces_of_odd_finrank (by rw [hd]; decide)⟩
  intro P
  apply Ideal.ramificationIdx_eq_one_iff.mp
  by_cases h : P.asIdeal = ⊥
  · rw [h, Ideal.ramificationIdx_bot_eq_one]
  have hm := P.isPrime.isMaximal h
  exact ramificationIdx_eq_one_of_inertia_bot E P.asIdeal
    (inertia_bot_of_fixed_letter E hd π hin _ (hfix P.asIdeal hm))

end General

namespace CubicInduction

theorem relative_degree : Module.finrank D K = 3 :=
  (IsGalois.card_fixingSubgroup_eq_finrank D).symm.trans card_H

theorem relative_cyclic : IsCyclic Gal(K/D) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isCyclic_of_prime_card ((Nat.card_congr D.fixingSubgroupEquiv.symm.toEquiv).trans card_H)

attribute [local instance] Ideal.Quotient.field

/-- At every finite prime the absolute inertia on the three roots fixes a label. -/
theorem inertia_fixed_letter (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    (g : G) (hg : g ∈ Q.inertia G) : ∃ i, perm g i = i := by
  let p := (Q.under ℤ).absNorm
  have hp : Fact p.Prime := ⟨Nat.absNorm_under_prime Q⟩
  have hQ : Q.LiesOver (Ideal.span {(p : ℤ)}) := Int.liesOver_span_absNorm Q
  by_cases he : p = 23
  · rw [he] at hQ
    let := char_residue 23 Q
    obtain ⟨i, hf⟩ := common_fixed_point (reduced Q) (reduced_eq Q)
      (by simpa [reduced] using congrArg (Ideal.Quotient.mk Q) sum_roots)
    exact ⟨i, hf _ (.inr (inertia_action Q hg))⟩
  · rw [unramified he Q hg, map_one]
    exact ⟨0, rfl⟩

/-- Trivial inertia over the actual quadratic subfield, including above 23. -/
theorem relative_inertia (Q : Ideal (𝓞 K)) [Q.IsMaximal] :
    Q.inertia Gal(K/D) = ⊥ :=
  inertia_bot_of_fixed_letter D relative_degree perm perm_bij.1 Q (inertia_fixed_letter Q)

theorem relative_index (Q : Ideal (𝓞 K)) [Q.IsMaximal] :
    Q.ramificationIdx (𝓞 D) = 1 :=
  ramificationIdx_eq_one_of_inertia_bot D Q (relative_inertia Q)

/-- The inducing character is trivial on all relative inertia groups. -/
theorem chi_unramified (Q : Ideal (𝓞 K)) [Q.IsMaximal] (h : H)
    (hh : h.val ∈ Q.inertia G) : chi h = 1 := by
  have he : h = 1 := Subtype.ext (eq_one_of_fixed_letter perm perm_bij.1 H card_H
    h.property (inertia_fixed_letter Q h.val hh))
  rw [he, map_one]

/-- The extension of ℚ(√−23) of degree three is unramified everywhere. -/
theorem everywhere_unramified :
    Algebra.Unramified (𝓞 D) (𝓞 K) ∧ IsUnramifiedAtInfinitePlaces D K :=
  unramified_of_fixed_letters D relative_degree perm perm_bij.1
    (fun Q _ ↦ inertia_fixed_letter Q)

end CubicInduction
end
end Level23.Artin
