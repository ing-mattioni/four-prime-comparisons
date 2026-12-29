module
public import Level23.Artin
public import Level23.ZetaConvolution

/-!
The actual Euler product on Re(s) > 1. Absolute convergence of the
Dirichlet series gives summability of every prime-power subseries. We
sum the recurrence to evaluate it and verify that the denominator is
nonzero, including at the ramified prime.
-/

@[expose] public section

open OMA.P_mo_398280_R1_H4
namespace Level23
noncomputable section

/-- Evaluate the integral Hecke polynomial at a complex argument. -/
def primeDenom (p : ℕ) (z : ℂ) : ℂ :=
  ((etaEuler p).map (Int.castRingHom ℂ)).eval z

theorem primeDenom_eq (p : ℕ) (z : ℂ) :
    primeDenom p z = 1 - (e p : ℂ) * z + (chi23Val p : ℂ) * z^2 := by
  simp [primeDenom, etaEuler]

private theorem recurrence_sum {u : ℕ → ℂ} {a b : ℂ} (hu : Summable u)
    (h0 : u 0 = 1) (h1 : u 1 = a) (hr : ∀ k, u (k + 2) = a * u (k+1) - b * u k) :
    (∑' k, u k) * (1 - a + b) = 1 := by
  have h := hu.sum_add_tsum_nat_add 2
  have h' := hu.tsum_eq_zero_add
  have hv := (summable_nat_add_iff 1).mpr hu
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h0, h1, hr] at h
  rw [(hv.mul_left a).tsum_sub (hu.mul_left b), tsum_mul_left, tsum_mul_left] at h
  rw [h0] at h'
  linear_combination -h - a * h'

private theorem eta_term (s : ℂ) (n : ℕ) :
    LSeries.term (fun m ↦ (e m : ℂ)) s n = (e n : ℂ) * (n : ℂ) ^ (-s) := by
  apply LSeries.term_def₀
  rw [← fromRoots_eq]
  simp [fromRoots]

private theorem eta_term_pow (s : ℂ) (p k : ℕ) :
    LSeries.term (fun m ↦ (e m : ℂ)) s (p ^ k) = (e (p ^ k) : ℂ) * ((p : ℂ) ^ (-s)) ^ k := by
  rw [eta_term, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

/-- At every rational prime, the summed subseries is a two-sided inverse. -/
theorem prime_sum_mul_denom {s : ℂ} (hs : 1 < s.re) (p : ℕ) (hp : p.Prime) :
    (∑' k : ℕ, LSeries.term (fun n ↦ (e n : ℂ)) s (p ^ k)) *
      primeDenom p ((p : ℂ) ^ (-s)) = 1 := by
  have h : Summable (LSeries.term (fun n ↦ (e n : ℂ)) s) := eta_LSeriesSummable hs
  rw [primeDenom_eq]
  refine recurrence_sum (h.comp_injective (Nat.pow_right_injective hp.one_lt)) ?_ ?_ ?_
  · simp [e_one]
  · simp [eta_term]
  · intro k
    simp only [eta_term_pow, prime_power p hp k, Int.cast_sub, Int.cast_mul]
    rw [pow_add, pow_add _ k 1]
    ring

theorem primeDenom_ne_zero {s : ℂ} (hs : 1 < s.re) (p : ℕ) (hp : p.Prime) :
    primeDenom p ((p : ℂ) ^ (-s)) ≠ 0 := by
  have h := prime_sum_mul_denom hs p hp
  intro he
  simp [he] at h

/-- Euler product over all primes, with convergence over finite subsets
of the primes in the whole half-plane of absolute convergence. -/
theorem eta_euler_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (primeDenom p ((p.val : ℂ) ^ (-s)))⁻¹)
      (LSeries (fun n ↦ (e n : ℂ)) s) := by
  let f := LSeries.term (fun n ↦ (e n : ℂ)) s
  have h1 : f 1 = 1 := by simp [f, e_one]
  have hmul {m n} (h : Nat.Coprime m n) : f (m * n) = f m * f n := by
    simp only [f, eta_term, multiplicative h, Int.cast_mul, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    ring
  have h : Summable f := eta_LSeriesSummable hs
  have hf (p : Nat.Primes) : (∑' k : ℕ, f (p.val ^ k)) =
      (primeDenom p ((p.val : ℂ) ^ (-s)))⁻¹ :=
    eq_inv_of_mul_eq_one_left (prime_sum_mul_denom hs p p.property)
  have hprod := EulerProduct.eulerProduct_hasProd h1 hmul h.norm (by rfl)
  simp only [hf] at hprod
  exact hprod

end
end Level23
