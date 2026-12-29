module
public import Level23.IdealCount
public import Level23.ZetaConvolution

/-!
The Dedekind zeta function of ℚ[X]/(X³ − X − 1) in the half-plane of
absolute convergence. The coefficients e are those of η(z)η(23z) by
Level23.eta_series. No meromorphic continuation is used.
-/

@[expose] public section

open NumberField
namespace Level23
open CubicField

/-- Two different primes above 23, both of residual degree one. -/
theorem ideal_count_23 (k : ℕ) :
    (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 23 ^ k} : ℤ) = (k : ℤ) + 1 := by
  have hp : Nat.Prime 23 := by decide
  have h (i : ℕ) : e (23 ^ i) = 1 := by
    rw [prime_power_explicit 23, ramified.2]
    simp [localTerm]
  rw [ideal_count _ (pow_pos hp.pos _), Nat.sum_divisors_prime_pow hp]
  simp [h]

/-- Absolute convergence and the value of the series counting ideals. -/
theorem dedekind_zeta_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) s
      (riemannZeta s * LSeries (fun n ↦ (e n : ℂ)) s) :=
  zeta_hasSum_of_ideal_count F ideal_count hs

/-- Dedekind zeta factorization for the cubic field. -/
theorem dedekind_zeta_factorization {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta F s = riemannZeta s * LSeries (fun n ↦ (e n : ℂ)) s :=
  (dedekind_zeta_hasSum hs).LSeries_eq

/-- The same identity with the eta coefficients replaced entirely by
prime-field root counts and the exponents of the index. -/
theorem dedekind_zeta_from_roots {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta F s = riemannZeta s * LSeries (fun n ↦ (fromRoots n : ℂ)) s := by
  simp_rw [fromRoots_eq]
  exact dedekind_zeta_factorization hs

end Level23
