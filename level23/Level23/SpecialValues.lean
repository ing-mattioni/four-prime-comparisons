module
public import Level23.CubicContinuation

/-! The derivative at each trivial zero in terms of a reflected value of
the completed function. The first derivative uses the residue of the
Dedekind zeta function of the cubic field. -/

@[expose] public section
open Complex NumberField
namespace Level23
noncomputable section

private lemma inv_gamma_shift (z : ℂ) : (Gamma z)⁻¹ = z * (Gamma (z + 1))⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Gamma_add_one z hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- At the poles of Γ its entire reciprocal has a simple zero. -/
theorem inv_gamma_deriv (n : ℕ) :
    HasDerivAt (fun z : ℂ ↦ (Gamma z)⁻¹) ((-1 : ℂ) ^ n * n.factorial) (-(n : ℂ)) := by
  have he : (fun z : ℂ ↦ (Gamma z)⁻¹) = fun z : ℂ ↦ z * (Gamma (z + 1))⁻¹ :=
    funext inv_gamma_shift
  induction n with
  | zero =>
    have hd := (hasDerivAt_id' (0 : ℂ)).mul
      ((differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)) 0).hasDerivAt
    rw [he]
    simpa [Function.comp_def, Pi.mul_def] using hd
  | succ n ih =>
    let z : ℂ := -((n + 1 : ℕ) : ℂ)
    have h : z + 1 = -(n : ℂ) := by simp [z]
    rw [← h] at ih
    have hh := ih.comp z ((hasDerivAt_id' z).add_const 1)
    have hd := (hasDerivAt_id' z).mul hh
    change HasDerivAt (fun t : ℂ ↦ t * (Gamma (t + 1))⁻¹)
        (1 * (Gamma (z + 1))⁻¹ + z * ((-1) ^ n * n.factorial * 1)) z at hd
    rw [he]
    convert hd using 1
    rw [h, Gamma_neg_nat_eq_zero, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    simp only [z, Nat.cast_succ, inv_zero]
    ring

/-- An explicit derivative at all nonpositive integers. -/
theorem etaL_deriv_neg_nat (n : ℕ) :
    HasDerivAt etaL (completedL (1 + n) * levelScale ^ n * ((-1 : ℂ) ^ n * n.factorial))
      (-(n : ℂ)) := by
  have h : Differentiable ℂ (fun s : ℂ ↦ levelScale ^ s) :=
    differentiable_id.const_cpow (.inl levelScale_ne_zero)
  have hg := completedL_entire.mul (h.inv levelScale_pow_ne_zero)
  have hd := (hg _).hasDerivAt.mul (inv_gamma_deriv n)
  have he : completedL (-(n : ℂ)) = completedL (1 + n) := by
    simpa only [sub_neg_eq_add] using (functional_equation (-(n : ℂ))).symm
  simpa only [Pi.inv_apply, Pi.mul_def, Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_add, he,
    cpow_neg, inv_inv, cpow_natCast] using! hd

theorem completedL_one : completedL 1 = levelScale * etaL 1 := by
  have h : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  rw [completedL_eq_gamma h, Gamma_one, cpow_one, mul_one]

theorem etaL_deriv_zero :
    HasDerivAt etaL (levelScale * dedekindZeta_residue CubicField.F) 0 := by
  simpa [completedL_one, etaL_one] using etaL_deriv_neg_nat 0

theorem etaL_deriv_zero_ne_zero : deriv etaL 0 ≠ 0 := by
  rw [etaL_deriv_zero.deriv]
  exact mul_ne_zero levelScale_ne_zero (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero _))

end
end Level23
