module
public import Level23.HeckeIdentity
public import Level23.Multiplicativity

@[expose] public section

/-!
The coefficients here are the stabilized integral eta coefficients of
Identity.lean, with analytic expansion given by eta_series in Euler.lean.
-/
open OMA.P_mo_398280_R1_H4
namespace Level23

theorem hecke_relation : HeckeRelation := hecke_integer

theorem multiplicative {m n : ℕ} (h : m.Coprime n) :
    e (m*n) = e m * e n := hecke_relation.multiplicative h

theorem prime_power (p : ℕ) (hp : p.Prime) (k : ℕ) :
    e (p ^ (k + 2)) =
      e p * e (p ^ (k + 1)) - chi23Val p * e (p ^ k) :=
  hecke_relation.prime_power p hp k

theorem prime_power_explicit (p : ℕ) [Fact p.Prime] (k : ℕ) :
    e (p^k) = localTerm (rootCount p) k :=
  hecke_relation.prime_power_explicit p k

theorem local_series (p : ℕ) [Fact p.Prime] :
    PowerSeries.mk (fun k : ℕ ↦ e (p ^ k)) * (cubicEuler p : PowerSeries ℤ) = 1 :=
  hecke_relation.local_series p

/-- All indices, including 1 and multiples of the discriminant. -/
theorem all_positive (n : ℕ) (hn : 0 < n) :
    e n = ∏ p ∈ n.primeFactors, localTerm (primeRoots p) (n.factorization p) :=
  hecke_relation.all_positive n hn

/-- Include the zero constant term explicitly for the analytic expansion. -/
noncomputable def fromRoots (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, localTerm (primeRoots p) (n.factorization p)

theorem fromRoots_eq (n : ℕ) : fromRoots n = e n := by
  by_cases hn : n = 0
  · subst n
    have hz : (e 0 : ℂ) = 0 := (theta_eta_coeff 0).symm.trans b_zero
    simp only [fromRoots, ↓reduceIte]
    exact_mod_cast hz.symm
  rw [fromRoots, ite_eq_right hn, all_positive n (Nat.pos_of_ne_zero hn)]

theorem eta_series_from_roots (z : UpperHalfPlane) :
    HasSum (fun n : ℕ ↦ (fromRoots n : ℂ) • Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (ModularForm.eta (z : ℂ) * ModularForm.eta (23 * (z : ℂ))) := by
  simp_rw [fromRoots_eq]
  exact eta_series z

/-- Among normalized multiplicative sequences the formal local inverses
determine every positive coefficient uniquely. -/
theorem unique_coefficients (a : ℕ → ℤ) (ha : a 1 = 1)
    (hm : ∀ m n : ℕ, m.Coprime n → a (m*n) = a m * a n)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime],
      PowerSeries.mk (fun k : ℕ ↦ a (p ^ k)) * (cubicEuler p : PowerSeries ℤ) = 1)
    (n : ℕ) (hn : 0 < n) : a n = e n := by
  rw [Nat.multiplicative_factorization a hm ha hn.ne',
      Nat.prod_factorization_eq_prod_primeFactors, all_positive n hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have he := local_series p
  have h : PowerSeries.mk (fun k : ℕ ↦ a (p ^ k)) =
      PowerSeries.mk (fun k : ℕ ↦ e (p ^ k)) := by
    calc
      _ = PowerSeries.mk (fun k : ℕ ↦ a (p ^ k)) *
          (PowerSeries.mk (fun k : ℕ ↦ e (p ^ k)) *
          (cubicEuler p : PowerSeries ℤ)) := by rw [he, mul_one]
      _ = _ := by rw [mul_left_comm, hs, mul_one]
  rw [primeRoots_eq, ← prime_power_explicit]
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff (n.factorization p)) h

end Level23
