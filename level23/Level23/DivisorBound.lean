module
public import Level23.AllPositive

@[expose] public section

/-!
# A divisor bound for the weight-one eta product
-/

namespace Level23

theorem abs_localTerm_le (r k : ℕ) : |localTerm r k| ≤ (k : ℤ) + 1 := by
  rw [abs_le]
  unfold localTerm
  split_ifs <;> omega

/-- At every positive index the absolute Fourier coefficient is at most
the number of positive divisors. This includes multiples of 23. -/
theorem divisor_bound (n : ℕ) (hn : 0 < n) :
    |e n| ≤ (n.divisors.card : ℤ) := by
  rw [all_positive n hn, Nat.card_divisors hn.ne', Finset.abs_prod, Nat.cast_prod]
  refine Finset.prod_le_prod₀ (fun p _ ↦ abs_nonneg _) fun p _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact abs_localTerm_le _ _

/-- Equality occurs precisely when every prime factor splits completely.
For n = 1 the condition on the right is vacuous. -/
theorem divisor_bound_eq_iff (n : ℕ) (hn : 0 < n) :
    |e n| = (n.divisors.card : ℤ) ↔ ∀ p ∈ n.primeFactors, primeRoots p = 3 := by
  rw [all_positive n hn, Nat.card_divisors hn.ne', Finset.abs_prod, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  constructor
  · intro he p hp
    by_contra h
    refine (ne_of_lt ?_) he
    apply Finset.prod_lt_prod₀
    · intro q hq
      refine lt_of_le_of_ne (abs_nonneg _) ?_
      intro hz
      have hpos : (0 : ℤ) < ∏ q ∈ n.primeFactors, ((n.factorization q : ℤ) + 1) :=
        Finset.prod_pos fun _ _ ↦ by positivity
      rw [← he, Finset.prod_eq_zero hq hz.symm] at hpos
      exact lt_irrefl _ hpos
    · exact fun _ _ ↦ abs_localTerm_le _ _
    · refine ⟨p,hp,?_⟩
      obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
      have := hprime.factorization_pos_of_dvd hn.ne' hd
      rw [abs_lt]
      unfold localTerm
      split_ifs <;> omega
  · intro h
    apply Finset.prod_congr rfl
    intro p hp
    simp [h p hp, localTerm, abs_of_nonneg (show (0 : ℤ) ≤ n.factorization p + 1 by positivity)]

/-- Infinitely many sharp examples, including arbitrarily high powers. -/
theorem divisor_bound_59 (k : ℕ) :
    |e (59 ^ k)| = ((59 ^ k : ℕ).divisors.card : ℤ) := by
  have hp : Nat.Prime 59 := by decide
  have : Fact (Nat.Prime 59) := ⟨hp⟩
  apply (divisor_bound_eq_iff _ (pow_pos hp.pos k)).mpr
  by_cases hk : k = 0
  · simp [hk]
  rw [Nat.primeFactors_prime_pow hk hp]
  intro p h
  obtain rfl : p = 59 := Finset.mem_singleton.mp h
  rw [primeRoots_eq]
  have hs : IsSquare (-23 : ZMod 59) := ⟨6, by decide +revert⟩
  exact (split_three_iff (by decide +revert) hs).mpr ⟨4, by decide +revert⟩

end Level23
