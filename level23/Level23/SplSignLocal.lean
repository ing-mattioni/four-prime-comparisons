module
public import Level23.SplSignBase
public import Level23.GeoPrimeMain

/-! The sign representation has trivial inertia invariants at every
ramified prime. Elsewhere the sign is read from the corrected decomposition
type, even at prime divisors of the index of the cubic power order. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical ComplexConjugate
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Geom

variable (m : Parameter)

theorem sign_ramified (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    (hn : Q.inertia Gal(L m/ℚ) ≠ ⊥) :
    LocalFixed (signRep m) (Q.inertia _) = ⊥ := by
  rw [Ne, Subgroup.eq_bot_iff_forall] at hn
  push Not at hn
  obtain ⟨t, ht, ht1⟩ := hn
  obtain ⟨i,hi⟩ := inertia_common_label m Q
  have ht' : action m t ≠ 1 := fun e => ht1 (action_injective m (e.trans (map_one _).symm))
  have hs : ∀ s : S, s ≠ 1 → (∃ j, s j = j) → Equiv.Perm.sign s = -1 := by decide +kernel
  apply bot_unique
  intro x hx
  have he : signRep m t x = x := hx ⟨t,ht⟩
  rw [sign_apply,hs (action m t) ht' ⟨i,hi _ ht⟩] at he
  simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul] at he
  exact (Submodule.mem_bot ℂ).mpr (by linear_combination -he / 2)

theorem sign_unramified (Q : Ideal (𝓞 (L m))) (ht : Q.inertia Gal(L m/ℚ) = ⊥) :
    LocalFixed (signRep m) (Q.inertia _) = ⊤ := by
  rw [ht]
  apply top_unique
  intro x _
  rw [Representation.mem_invariants]
  rintro ⟨g, hg⟩
  change signRep m g x = x
  rw [Subgroup.mem_bot.mp hg,map_one]
  rfl

theorem sign_frobenius (p : ℕ) [Fact p.Prime] (hd : ¬ p ∣ (disc m).natAbs)
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    LinearMap.det (rep m g) = nebentypus (disc m) p := by
  obtain ⟨a,he,_⟩ := normalized_discr m
  have hs : ∀ s : S, ((Equiv.Perm.sign s : ℤˣ) : ℤ) =
      let n := (Finset.univ.filter (fun i => s i = i)).card
      if n = 2 then 0 else if n = 1 then -1 else 1 := by decide +kernel
  rw [determinant_sign,nebentypus_prime m he p,detTerm,Prime.code_fixed m p hd Q hg,hs]

theorem sign_conductor : IsArtinConductor (signRep m) (level m) := by
  obtain ⟨a,he,hs⟩ := normalized_discr m
  have hs' := Int.squarefree_natAbs.mpr hs
  refine ⟨hs'.ne_zero,?_⟩
  intro p hp Q hq hQ
  refine ⟨((Lattice.conductor_discr m).2 p Q).1,?_⟩
  rw [artinExponent,swanExponent_of_tame _ _ (tame_all m p Q),add_zero]
  change ((disc m).natAbs.factorization p : ℚ) = _
  by_cases h : p ∣ (disc m).natAbs
  · have hr := sign_ramified m Q ((ramified_iff_factor m he hs p Q).mpr h)
    unfold LocalFixed at hr
    rw [Nat.factorization_eq_one_of_squarefree hs' hp.out h,fixedDefect,hr]
    simp
  rw [Nat.factorization_eq_zero_of_not_dvd h,
    not_ne_iff.mp (mt (ramified_iff_factor m he hs p Q).mp h), fixedDefect_bot]

end
end Level23.Artin.CubicFamily.Split
