module
public import Level23.CubicField
public import Level23.FactorDegrees
public import Level23.IdealSieve
public import Level23.NormFactors

/-!
The ideal-count formula for the cubic field, including the norms divisible by 23.
We first compare local denominators. A finite difference in the p-exponent
then recovers the eta coefficients, with no division of formal power series.
-/

@[expose] public section

open NumberField Level23.IdealSieve
open scoped Classical
namespace Level23
open CubicField

open Polynomial in
/-- The extra factor 1 - X accounts for the Riemann zeta function. -/
theorem ideal_denominator (p : ℕ) [Fact p.Prime] :
    (∏ P ∈ above F p, (1 - X ^ P.inertiaDeg ℤ : ℤ[X])) = (1 - X) * cubicEuler p := by
  rw [above, norm_factors α p (good p), RingOfIntegers.monicFactorsMod, minpoly_α]
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    using cubic_factors p

open PowerSeries in
theorem ideal_series {m p : ℕ} [Fact p.Prime] (hm : ¬ p ∣ m) :
    (mk fun k ↦ count F (p ^ k * m)) * (1 - X) =
      C (count F m) * mk (fun k ↦ e (p ^ k)) := by
  have hd := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (ideal_denominator p)
  rw [map_prod] at hd
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at hd
  have h := remove_all F hm
  rw [hd, ← mul_assoc] at h
  rw [← h, mul_assoc, mul_comm (cubicEuler p : PowerSeries ℤ), local_series, mul_one]

/-- At each step the new ideals contribute exactly a_(p^k) times the
number of ideals of the coprime part. -/
theorem ideal_step {m p : ℕ} [Fact p.Prime] (hm : ¬ p ∣ m) (k : ℕ) :
    count F (p ^ (k + 1) * m) - count F (p ^ k * m) = count F m * e (p ^ (k + 1)) := by
  have h := congrArg (PowerSeries.coeff (k + 1)) (ideal_series hm)
  rwa [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h

theorem ideal_power_mul {m p : ℕ} [hp : Fact p.Prime] (hm : ¬ p ∣ m) (k : ℕ) :
    count F (p ^ k * m) = (∑ d ∈ (p ^ k).divisors, e d) * count F m := by
  rw [Nat.sum_divisors_prime_pow hp.out]
  induction k with
  | zero => simp [e_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih, mul_comm (e _)]
    exact (sub_eq_iff_eq_add'.mp (ideal_step hm k))

open ArithmeticFunction in
theorem divisor_sum_mul {m n : ℕ} (hmn : m.Coprime n) :
    (∑ d ∈ (m*n).divisors, e d) = (∑ d ∈ m.divisors, e d) * ∑ d ∈ n.divisors, e d := by
  have h0 : e 0 = 0 := by rw [← fromRoots_eq]; simp [fromRoots]
  let a : ArithmeticFunction ℤ := ⟨e, h0⟩
  have ha : a.IsMultiplicative := ⟨e_one, fun h ↦ multiplicative h⟩
  have h := (ha.mul isMultiplicative_zeta.natCast).2 hmn
  simp only [coe_mul_zeta_apply] at h
  exact h

/-- Count actual integral ideals in the non-normal degree-three field. -/
theorem ideal_count (n : ℕ) (hn : 0 < n) :
    (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℤ) = ∑ d ∈ n.divisors, e d := by
  change count F n = _
  induction n using Nat.recOnPrimePow with
  | zero => exact (lt_irrefl _ hn).elim
  | one => simp [count_one, e_one]
  | prime_pow_mul m p k hp hm _ ih =>
    have : Fact p.Prime := ⟨hp⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun he ↦ hm (he.symm ▸ dvd_zero p))
    rw [ideal_power_mul hm, divisor_sum_mul ((hp.coprime_iff_not_dvd.mpr hm).pow_left k),
      ih hm0]

end Level23
