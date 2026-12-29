module
public import Level23.Euler
public import Level23.CoefficientCore

@[expose] public section

/-!
# From a weight-one Hecke relation to every positive index

The analytic input is isolated in `HeckeRelation`. The finite product below
only uses the factorization of the index and the numbers of distinct roots
of the cubic at its prime divisors. In particular it uses no eta coefficients.
-/

open OMA.P_mo_398280_R1_H4 PowerSeries
open scoped Classical
namespace Level23
noncomputable section

/-- The coefficient identity for a normalized weight-one Hecke eigenform.
At the bad prime the second term vanishes because the character is zero. -/
def HeckeRelation : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ,
    e (p * n) + (if p ∣ n then chi23Val p * e (n / p) else 0) = e p * e n

/-- The number of distinct roots at a prime. The extension to nonprimes
is never used in the product over prime divisors. -/
def primeRoots (p : ℕ) : ℕ :=
  if hp : p.Prime then @rootCount p ⟨hp⟩ else 0

lemma primeRoots_eq (p : ℕ) [hp : Fact p.Prime] : primeRoots p = rootCount p := by
  simp [primeRoots, hp.out]

namespace HeckeRelation

private theorem toLaw (H : HeckeRelation) : HeckeLaw Nat.Prime e (fun p ↦ chi23Val p) := H

/-- The same recurrence works at every prime, including 23. -/
theorem prime_power (H : HeckeRelation) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    e (p ^ (k + 2)) =
      e p * e (p ^ (k + 1)) - chi23Val p * e (p ^ k) :=
  H.toLaw.prime_power hp hp.pos k

/-- Multiplicativity is for coprime indices. No condition on their
prime divisors relative to the level is required. -/
theorem multiplicative (H : HeckeRelation) {m n : ℕ} (hmn : m.Coprime n) :
    e (m * n) = e m * e n := by
  refine H.toLaw.multiplicative e_one ?_ hmn
  intro t ht
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ht.ne'
  exact ⟨p,hp,hp.one_lt,hd⟩

private theorem chi_bad : chi23Val ((23 : ℕ) : ZMod 23) = 0 := by decide

theorem cubic_data (p : ℕ) [Fact p.Prime] :
    HeckeLaw.cubicData (rootCount p) (e p) (chi23Val p) := by
  unfold HeckeLaw.cubicData
  by_cases h : p = 23
  · subst p
    exact Or.inr (Or.inl ⟨ramified.2,ramified.1,chi_bad⟩)
  rw [all_primes, character_iff h]
  by_cases hs : IsSquare (-23 : ZMod p)
  · rcases split_rootCount h hs with hr | hr <;> norm_num [hr, hs]
  · norm_num [(inert_prime hs).1, hs]

/-- Closed local formula. A three-cycle contributes the repeating
sequence 1, −1, 0. A transposition contributes 1, 0 periodically. -/
theorem prime_power_explicit (H : HeckeRelation) (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    e (p ^ k) = localTerm (rootCount p) k :=
  H.toLaw.prime_power_explicit e_one hp.out hp.out.pos (cubic_data p) k

private lemma shift_one (f : PowerSeries ℤ) (n : ℕ) :
    coeff n (f * X) = if 1 ≤ n then coeff (n-1) f else 0 := by
  simpa only [pow_one] using coeff_mul_X_pow' f 1 n

/-- The generating series of the actual prime-power coefficients is
the formal inverse of the cubic polynomial defined by splitting type. -/
theorem local_series (H : HeckeRelation) (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.mk (fun k : ℕ ↦ e (p ^ k)) * (cubicEuler p : PowerSeries ℤ) = 1 := by
  rw [← euler_eq, etaEuler]
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_add, mul_sub, mul_one, ← mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_add, map_sub, shift_one, coeff_mul_X_pow', coeff_mul_C, coeff_mul_C, coeff_mk,
    coeff_mk, coeff_mk, coeff_one]
  match n with
  | 0 => norm_num [e_one]
  | 1 => norm_num [e_one]
  | k + 2 =>
    simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega,
      show k + 2 ≠ 0 by omega, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
      show k + 2 - 2 = k by omega]
    rw [H.prime_power p hp.out k]
    ring

/-- A finite formula at every positive integer, with the empty
product at `n = 1`. -/
theorem all_positive (H : HeckeRelation) (n : ℕ) (hn : 0 < n) :
    e n = ∏ p ∈ n.primeFactors, localTerm (primeRoots p) (n.factorization p) := by
  rw [Nat.multiplicative_factorization e (fun _ _ ↦ H.multiplicative) e_one hn.ne',
      Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [primeRoots_eq, H.prime_power_explicit]

end HeckeRelation
end
end Level23
