module
public import Level23.SplSignReflection

/-! Boundary values and trivial zeros for the odd character.
The completed function has no zeros outside the open critical strip. -/
@[expose] public section
open Complex DirichletCharacter
namespace Level23.Artin.CubicFamily.Split
noncomputable section
variable (m : Parameter)

local instance nonzeroDiscSplBoundary (m : Parameter) : NeZero (disc m).natAbs :=
  ⟨(level_pos m).ne'⟩

theorem sign_nonzero_right {s : ℂ} (hs : 1 ≤ s.re) : signCompleted m s ≠ 0 := by
  have hn : (↑(Real.sqrt (level m)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast level_pos m)).ne'
  apply mul_ne_zero (cpow_ne_zero_iff.mpr (.inl hn))
  intro h
  have he := LFunction_ne_zero_of_one_le_re (nebentypus (disc m)) (.inl (sign_nontrivial m)) hs
  have hs0 : s ≠ 0 := by intro h0; norm_num [h0] at hs
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl hs0),h,zero_div] at he
  exact he rfl

theorem sign_critical_strip {s : ℂ} (h : signCompleted m s = 0) : 0 < s.re ∧ s.re < 1 := by
  refine ⟨?_,lt_of_not_ge (fun hs => sign_nonzero_right m hs h)⟩
  apply lt_of_not_ge
  intro hs
  have ht : 1 ≤ (1-s).re := by simp [hs]
  exact sign_nonzero_right m ht ((sign_reflection m s).trans h)

theorem sign_trivial_zero (n : ℕ) :
    signL m (-(2*n)-1) = 0 ∧ signCompleted m (-(2*n)-1) ≠ 0 := by
  refine ⟨(sign_odd m).LFunction_neg_two_mul_nat_sub_one n,?_⟩
  intro h
  have hp := (sign_critical_strip m h).1
  simp at hp
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem sign_endpoints :
    signL m 0 = signCompleted m 0 ∧ signCompleted m 0 = signCompleted m 1 ∧
    signCompleted m 1 = (↑(Real.sqrt (level m)) : ℂ) * (signL m 1 / Real.pi) := by
  have hN : (disc m).natAbs ≠ 1 := by
    have := level_mod_eight m (normalized_discr m).choose_spec.1
    omega
  have hg := Gammaℝ_mul_Gammaℝ_add_one 1
  rw [Gammaℝ_one,one_mul,Gammaℂ_one] at hg
  refine ⟨?_,by simpa using (sign_reflection m 0).symm,?_⟩
  · rw [signL,LFunction_eq_completed_div_gammaFactor _ _ (.inr hN),
      (sign_odd m).gammaFactor_def,zero_add,Gammaℝ_one,div_one,signCompleted,cpow_zero,one_mul]
  · have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [signL,LFunction_eq_completed_div_gammaFactor _ _ (.inr hN),
      (sign_odd m).gammaFactor_def,hg,signCompleted,cpow_one,one_div,div_inv_eq_mul,mul_div_cancel_right₀ _ hπ]

end
end Level23.Artin.CubicFamily.Split
