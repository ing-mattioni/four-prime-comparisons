module
public import Level23.SplSignBase

/-! The primitive odd quadratic constituent. Use the Dirichlet series,
not the quotient of two zeta functions, to continue its Euler factors. -/
@[expose] public section
open Complex Polynomial DirichletCharacter
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Reciprocity
variable (m : Parameter)

local instance nonzeroDiscSplAnalytic (m : Parameter) : NeZero (disc m).natAbs :=
  ⟨(level_pos m).ne'⟩

theorem sign_odd : (nebentypus (disc m)).Odd :=
  nebentypus_odd m (normalized_discr m).choose_spec.1

theorem sign_nontrivial : nebentypus (disc m) ≠ 1 := by
  intro h
  have he := sign_odd m
  rw [h,DirichletCharacter.Odd] at he
  rw [MulChar.one_apply (by simp)] at he
  norm_num at he

def signL := LFunction (nebentypus (disc m))

def signCompleted (s : ℂ) :=
  (↑(Real.sqrt (level m)) : ℂ) ^ s * completedLFunction (nebentypus (disc m)) s

theorem sign_entire : Differentiable ℂ (signL m) ∧ Differentiable ℂ (signCompleted m) := by
  have hp := level_pos m
  have hn : (↑(Real.sqrt (level m)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne'
  refine ⟨differentiable_LFunction (sign_nontrivial m),?_⟩
  apply Differentiable.mul _ (differentiable_completedLFunction (sign_nontrivial m))
  exact differentiable_id.const_cpow (Or.inl hn)

theorem sign_continues : (signFactors m).Continues (signL m) (signCompleted m) := by
  obtain ⟨ha,hb⟩ := sign_entire m
  refine ⟨entire_mero ha,entire_mero hb,?_,?_⟩
  · intro s hs
    rw [signL,LFunction_eq_LSeries _ hs]
    rw [show (signFactors m).localValue s = fun p : Nat.Primes =>
        (1 - nebentypus (disc m) p.val * (p.val : ℂ)^(-s))⁻¹ by
      funext p
      simp [Factors.localValue,signFactors]]
    exact (nebentypus (disc m)).LSeries_eulerProduct_hasProd hs
  intro s hs
  have hn : s ≠ 0 := by intro h; norm_num [h] at hs
  have hp : 0 < (s+1).re := by simp; linarith
  simp only [signL,signFactors,signCompleted,LFunction_eq_completed_div_gammaFactor _ s (.inl hn),
    (sign_odd m).gammaFactor_def]
  rw [mul_assoc,mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hp)]

end
end Level23.Artin.CubicFamily.Split
