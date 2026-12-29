module
public import Level23.Cubic

@[expose] public section

/-!
# Frobenius lifts and nontrivial inertia above 23

In a Galois number field containing an integral square root of −23,
every prime above 23 contains that square root. Its square therefore
contains the extended ideal (23). The ramification index is different
from one, so inertia has a nonidentity element.
-/

open NumberField

namespace Level23

/-- A prime above a given rational prime, together with a lift of arithmetic
Frobenius. The lift exists even when the inertia subgroup is nontrivial. -/
theorem exists_prime_frob {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [hp : Fact p.Prime] :
    ∃ Q : Ideal (𝓞 K), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ∃ g : Gal(K/ℚ), IsArithFrobAt ℤ g Q := by
  let P := Ideal.span {(p : ℤ)}
  have : P.IsPrime := Ideal.isPrime_span_singleton_of_prime
    (Nat.prime_iff_prime_int.mp hp.out)
  have hP : P ≠ ⊥ := by simp [P, hp.out.ne_zero]
  obtain ⟨⟨Q, hQ, hQP⟩⟩ := P.nonempty_primesOver (S := 𝓞 K)
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP Q
  have : Finite ((𝓞 K) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ0
  exact ⟨Q, hQ.isMaximal hQ0, hQP, IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) Q⟩

/-- Reduction at a prime above p has characteristic p. -/
theorem char_residue {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] : CharP ((𝓞 K) ⧸ Q) p := by
  have : CharP (ℤ ⧸ Ideal.span {(p : ℤ)}) p :=
    ringChar.of_eq (Int.ringChar_idealQuot p)
  exact CharP.of_ringHom_of_ne_zero
    (algebraMap (ℤ ⧸ Ideal.span {(p : ℤ)}) ((𝓞 K) ⧸ Q)) p hp.out.ne_zero

/-- On the residue field the chosen lift acts as the p-th power map. -/
theorem frob_reduction {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 K)) [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(K/ℚ)} (hg : IsArithFrobAt ℤ g Q) (x : 𝓞 K) :
    Ideal.Quotient.mk Q (g • x) = Ideal.Quotient.mk Q x ^ p := by
  have h : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← Q.over_def (Ideal.span {(p : ℤ)}), Int.card_ideal_quot]
  rw [← map_pow, Ideal.Quotient.eq, ← h]
  exact hg x

/-- An integral square root of −23 forces nontrivial inertia at 23. -/
theorem inertia23 {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (Q : Ideal (𝓞 K)) [hQ : Q.IsPrime] [Q.LiesOver (Ideal.span {(23 : ℤ)})]
    (d : 𝓞 K) (hd : d ^ 2 = -23) :
    ∃ g : Gal(K/ℚ), g ∈ Q.inertia Gal(K/ℚ) ∧ g ≠ 1 := by
  let p := Ideal.span {(23 : ℤ)}
  have hp0 : p ≠ ⊥ := by simp [p]
  have hp : p.IsPrime := by
    exact Ideal.isPrime_span_singleton_of_prime
      (Int.prime_iff_natAbs_prime.mpr (by decide : (23 : ℤ).natAbs.Prime))
  have hm : p.map (algebraMap ℤ (𝓞 K)) ≤ Q :=
    Ideal.map_le_of_le_comap (Q.over_def p).le
  have hmap : p.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(23 : 𝓞 K)} := by
    simp [p, Ideal.map_span]
  have h23 : (23 : 𝓞 K) ∈ Q := by
    rwa [hmap, Ideal.span_singleton_le_iff_mem] at hm
  have hdQ : d ∈ Q := hQ.mem_of_pow_mem 2 (by rw [hd]; exact Q.neg_mem h23)
  have hs : p.map (algebraMap ℤ (𝓞 K)) ≤ Q ^ 2 := by
    rw [hmap, Ideal.span_singleton_le_iff_mem]
    simpa [hd] using (Q ^ 2).neg_mem (Ideal.pow_mem_pow hdQ 2)
  have hc : Nat.card (Q.inertia Gal(K/ℚ)) ≠ 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn p,
      Ideal.ramificationIdxIn_eq_ramificationIdx p Q Gal(K/ℚ),
      ← Ideal.ramificationIdx'_eq_ramificationIdx p Q hp0]
    exact (Ideal.ramificationIdx'_ne_one_iff hm).mpr hs
  by_contra! h
  apply hc
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun g k ↦ ?_⟩, ⟨1⟩⟩
  exact Subtype.ext ((h g g.property).trans (h k k.property).symm)

end Level23
