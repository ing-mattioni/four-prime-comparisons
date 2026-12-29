module
public import Level23.ArtinL

/-!
Comparison of the Mellin normalization with the pair of real gamma factors
for one positive and one negative eigenvalue of complex conjugation.
-/

@[expose] public section

open Complex
namespace Level23.Artin
noncomputable section

/-- With Mathlib's real gamma factors, the completion has an extra
constant factor of two. This does not change the reflection sign. -/
def completed (s : ℂ) : ℂ := 2 * completedL s

theorem gamma_normalization (s : ℂ) :
    (↑(Real.sqrt 23) : ℂ) ^ s * (Gammaℝ s * Gammaℝ (s + 1)) =
      2 * (levelScale ^ s * Gamma s) := by
  have he : levelScale ^ s = (↑(Real.sqrt 23) : ℂ) ^ s / (2 * ↑Real.pi) ^ s := by
    simpa only [levelScale, ofReal_mul, ofReal_ofNat] using
      div_cpow_ofReal_nonneg (Real.sqrt_nonneg 23)
        (show 0 ≤ 2 * Real.pi by positivity) s
  rw [Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def, cpow_neg, he, div_eq_mul_inv]
  ring

theorem completed_entire : Differentiable ℂ completed :=
  completedL_entire.const_mul _

theorem completed_reflection (s : ℂ) : completed (1 - s) = completed s := by
  simp only [completed, functional_equation]

/-- At every point of absolute convergence the completed function is the
archimedean factor times the convergent product of Artin determinants. -/
theorem completed_eq_product (D : ∀ p : Nat.Primes, LocalModel p)
    {s : ℂ} (hs : 1 < s.re) :
    completed s = (↑(Real.sqrt 23) : ℂ) ^ s * (Gammaℝ s * Gammaℝ (s + 1)) *
      ∏' p, ((D p).denominator s)⁻¹ := by
  rw [completed, gamma_normalization, (euler_product D hs).tprod_eq, etaL_eq_series hs,
    completedL_eq_series hs, mul_assoc (2 : ℂ)]
  rfl

end
end Level23.Artin
