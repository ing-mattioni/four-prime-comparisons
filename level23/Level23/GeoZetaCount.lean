module
public import Level23.FamSystem
public import Level23.IdealSieve

/-! Recovering actual cubic ideal counts from the local denominators.
The finite difference removes the zeta factor, including at the bad
primes of the chosen monogenic order. -/
@[expose] public section
open NumberField Level23.IdealSieve
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

open Polynomial in
def CubicIdealFactors (m : Parameter) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime],
    (∏ P ∈ above (Geom.F m) p, (1 - X ^ P.inertiaDeg ℤ : ℤ[X])) =
      (1-X) * explicitEuler m (disc m) p

namespace CubicIdealFactors
variable {m : Parameter} (h : CubicIdealFactors m)

open PowerSeries in
theorem inverse (m : Parameter) (p : ℕ) [hp : Fact p.Prime] :
    mk (fun k : ℕ => fourier m (disc m) (p^k)) *
    (explicitEuler m (disc m) p : PowerSeries ℤ) = 1 := by
  rw [euler_formula]
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_add, mul_sub, mul_one, ← mul_assoc]
  have shift (f : PowerSeries ℤ) (n : ℕ) :
      coeff n (f * X) = if 1 ≤ n then coeff (n-1) f else 0 := by
    simpa only [pow_one] using coeff_mul_X_pow' f 1 n
  apply PowerSeries.ext
  intro n
  rw [map_add, map_sub, shift, coeff_mul_X_pow', coeff_mul_C, coeff_mul_C, coeff_mk,
    coeff_mk, coeff_mk, coeff_one]
  match n with
  | 0 => norm_num [fourier_one]
  | 1 => norm_num [fourier_one]
  | k + 2 =>
    simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega,
      show k + 2 ≠ 0 by omega, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
      show k + 2 - 2 = k by omega]
    rw [recurrence m (disc m) hp.out k]
    ring

open ArithmeticFunction in
theorem divisor_sum (m : Parameter) {a b : ℕ} (hab : a.Coprime b) :
    (∑ d ∈ (a*b).divisors, fourier m (disc m) d) =
      (∑ d ∈ a.divisors, fourier m (disc m) d) * ∑ d ∈ b.divisors, fourier m (disc m) d := by
  let f : ArithmeticFunction ℤ := ⟨fourier m (disc m), fourier_zero _ _⟩
  have hf : f.IsMultiplicative := ⟨fourier_one _ _,fun h => fourier_mul _ _ h⟩
  have he := (hf.mul isMultiplicative_zeta.natCast).2 hab
  simp only [coe_mul_zeta_apply] at he
  exact he

include h

open PowerSeries in
theorem series {a p : ℕ} [Fact p.Prime] (ha : ¬ p ∣ a) :
    (mk fun k ↦ count (Geom.F m) (p ^ k * a)) * (1 - X) =
      C (count (Geom.F m) a) * mk (fun k ↦ fourier m (disc m) (p ^ k)) := by
  have hd := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (h p)
  rw [map_prod] at hd
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at hd
  have hr := remove_all (Geom.F m) ha
  rw [hd, ← mul_assoc] at hr
  rw [← hr, mul_assoc, mul_comm (explicitEuler m (disc m) p : PowerSeries ℤ), inverse, mul_one]

theorem step {a p : ℕ} [Fact p.Prime] (ha : ¬ p ∣ a) (k : ℕ) :
    count (Geom.F m) (p ^ (k + 1) * a) - count (Geom.F m) (p ^ k * a) =
      count (Geom.F m) a * fourier m (disc m) (p ^ (k + 1)) := by
  have ht := congrArg (PowerSeries.coeff (k + 1)) (h.series ha)
  rwa [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at ht

theorem power_mul {a p : ℕ} [hp : Fact p.Prime] (ha : ¬ p ∣ a) (k : ℕ) :
    count (Geom.F m) (p ^ k * a) =
      (∑ d ∈ (p ^ k).divisors, fourier m (disc m) d) * count (Geom.F m) a := by
  rw [Nat.sum_divisors_prime_pow hp.out]
  induction k with
  | zero => simp [fourier_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih, mul_comm (fourier _ _ _)]
    exact (sub_eq_iff_eq_add'.mp (h.step ha k))

theorem ideal_count (n : ℕ) (hn : 0 < n) :
    (Nat.card {I : Ideal (𝓞 (Geom.F m)) // Ideal.absNorm I = n} : ℤ) =
      ∑ d ∈ n.divisors, fourier m (disc m) d := by
  change count (Geom.F m) n = _
  induction n using Nat.recOnPrimePow with
  | zero => exact (lt_irrefl _ hn).elim
  | one => simp [count_one, fourier_one]
  | prime_pow_mul a p k hp ha _ ih =>
    have : Fact p.Prime := ⟨hp⟩
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun he ↦ ha (he.symm ▸ dvd_zero p))
    rw [h.power_mul ha, divisor_sum m ((hp.coprime_iff_not_dvd.mpr ha).pow_left k), ih ha0]

end CubicIdealFactors
end
end Level23.Artin.CubicFamily
