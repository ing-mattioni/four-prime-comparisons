module
public import Level23.DivisorBound
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.LSeries.Dirichlet

@[expose] public section

/-!
# The global Dirichlet series of the eta product

The convolution of the constant sequence with itself bounds our coefficients,
so the entire argument takes place in the half-plane of absolute convergence.
-/

open scoped LSeries.notation
open NumberField

namespace Level23

theorem one_convolution_apply (f : ℕ → ℂ) (n : ℕ) :
    (1 ⍟ f) n = ∑ d ∈ n.divisors, f d := by
  rw [LSeries.convolution_def]
  simp only [Pi.one_apply, one_mul]
  exact Nat.sum_divisorsAntidiagonal' fun _ d ↦ f d

/-- Absolute convergence throughout Re(s) > 1 by comparison with ζ(s)². -/
theorem eta_LSeriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (e n : ℂ)) s := by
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
  exact_mod_cast divisor_bound n (Nat.pos_of_ne_zero hn)

variable (K : Type*) [Field K] [NumberField K]

/-- A positive-index ideal count gives the Dedekind zeta factorization.
The norm-zero ideal does not enter the Dirichlet series. -/
theorem zeta_hasSum_of_ideal_count
    (h : ∀ n : ℕ, 0 < n →
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℤ) = ∑ d ∈ n.divisors, e d)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) s
      (riemannZeta s * LSeries (fun n ↦ (e n : ℂ)) s) := by
  have hf := (LSeriesHasSum_one hs).convolution (eta_LSeriesSummable hs).LSeriesHasSum
  refine (LSeriesHasSum_congr _ _ ?_).mp hf
  intro n hn
  rw [one_convolution_apply]
  exact_mod_cast (h n (Nat.pos_of_ne_zero hn)).symm

theorem zeta_of_ideal_count
    (h : ∀ n : ℕ, 0 < n →
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℤ) = ∑ d ∈ n.divisors, e d)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * LSeries (fun n ↦ (e n : ℂ)) s :=
  (zeta_hasSum_of_ideal_count K h hs).LSeries_eq

end Level23
