module
public import Level23.FamArithmetic
public import Level23.PrimeProduct

/-! Euler product for the corrected theta coefficients. -/
@[expose] public section
open scoped LSeries.notation
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter) (D : ℤ)
def seriesL := LSeries (fun n => (fourier m D n : ℂ))

/-- Absolute convergence throughout Re(s) > 1 by comparison with ζ(s)². -/
theorem series_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (fourier m D n : ℂ)) s := by
  have h := LSeriesSummable_one_iff.mpr hs
  have hh := h.convolution h
  rw [LSeriesSummable, ← summable_norm_iff] at hh ⊢
  refine hh.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine LSeries.norm_term_le s ?_
  rw [one_convolution_apply]
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast,
    Complex.norm_intCast]
  exact_mod_cast estimate m D n


def denom (p : Nat.Primes) (z : ℂ) : ℂ :=
  (((@explicitEuler m D p.val ⟨p.property⟩).map (Int.castRingHom ℂ))).eval z

theorem denom_eq (p : Nat.Primes) (z : ℂ) :
    denom m D p z = 1 - fourier m D p.val * z + detTerm m D p.val * z^2 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  simp [denom, euler_formula]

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

private theorem term_form (s : ℂ) (n : ℕ) :
    LSeries.term (fun n ↦ (fourier m D n : ℂ)) s n = (fourier m D n : ℂ) * (n : ℂ) ^ (-s) := by
  apply LSeries.term_def₀
  simp [fourier_zero]

private theorem term_form_pow (s : ℂ) (p k : ℕ) :
    LSeries.term (fun n ↦ (fourier m D n : ℂ)) s (p ^ k) = (fourier m D (p ^ k) : ℂ) * ((p : ℂ) ^ (-s)) ^ k := by
  rw [term_form, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

/-- At every rational prime, the summed subseries is a two-sided inverse. -/
theorem prime_sum {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    (∑' k : ℕ, LSeries.term (fun n ↦ (fourier m D n : ℂ)) s (p.val ^ k)) *
      denom m D p ((p.val : ℂ) ^ (-s)) = 1 := by
  have h : Summable (LSeries.term (fun n ↦ (fourier m D n : ℂ)) s) := series_summable m D hs
  rw [denom_eq]
  refine recurrence_sum (h.comp_injective (Nat.pow_right_injective p.property.one_lt)) ?_ ?_ ?_
  · simp [fourier_one]
  · simp [term_form]
  · intro k
    simp only [term_form_pow, recurrence m D p.property k, Int.cast_sub, Int.cast_mul]
    rw [pow_add, pow_add _ k 1]
    ring

theorem euler_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (denom m D p ((p.val : ℂ) ^ (-s)))⁻¹) (seriesL m D s) := by
  let f := LSeries.term (fun n ↦ (fourier m D n : ℂ)) s
  have h1 : f 1 = 1 := by simp [f, fourier_one]
  have hmul {x y} (h : Nat.Coprime x y) : f (x*y) = f x * f y := by
    simp only [f, term_form, fourier_mul m D h, Int.cast_mul, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    ring
  have h : Summable f := series_summable m D hs
  have hf (p : Nat.Primes) : (∑' k : ℕ, f (p.val ^ k)) =
      (denom m D p ((p.val : ℂ) ^ (-s)))⁻¹ :=
    eq_inv_of_mul_eq_one_left (prime_sum m D hs p)
  have hprod := EulerProduct.eulerProduct_hasProd h1 hmul h.norm (by rfl)
  simp only [hf] at hprod
  exact hprod

end
end Level23.Artin.CubicFamily
