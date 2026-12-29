module
public import Level23.SpecialValues
public import Level23.ZeroFree

/-! The completed function has zeros only in the closed critical strip.
The uncompleted function has simple trivial zeros at all nonpositive integers. -/

@[expose] public section

open Complex
namespace Level23

theorem completedL_ne_zero_right {s : ℂ} (hs : 1 < s.re) : completedL s ≠ 0 := by
  intro he
  exact etaL_ne_zero_right hs (by simp [etaL, he])

theorem completedL_ne_zero_left {s : ℂ} (hs : s.re < 0) : completedL s ≠ 0 := by
  rw [← functional_equation s]
  apply completedL_ne_zero_right
  rw [Complex.sub_re, Complex.one_re]
  linarith

theorem completedL_zero_in_strip {s : ℂ} (hs : completedL s = 0) :
    0 ≤ s.re ∧ s.re ≤ 1 :=
  ⟨le_of_not_gt fun h ↦ completedL_ne_zero_left h hs,
    le_of_not_gt fun h ↦ completedL_ne_zero_right h hs⟩

theorem etaL_zero_left_iff {s : ℂ} (hs : s.re < 0) :
    etaL s = 0 ↔ ∃ n : ℕ, s = -(n : ℂ) := by
  constructor
  · intro h
    by_contra! hne
    exact completedL_ne_zero_left hs (by rw [completedL_eq_gamma hne, h, mul_zero])
  · rintro ⟨n,rfl⟩
    exact etaL_trivial_zero n

theorem etaL_trivial_simple (n : ℕ) :
    etaL (-(n : ℂ)) = 0 ∧ deriv etaL (-(n : ℂ)) ≠ 0 := by
  refine ⟨etaL_trivial_zero n, ?_⟩
  by_cases hn : n = 0
  · simpa [hn] using etaL_deriv_zero_ne_zero
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hr : 1 < (1 + (n : ℂ)).re := by simpa using hp
  rw [(etaL_deriv_neg_nat n).deriv]
  exact mul_ne_zero (mul_ne_zero (completedL_ne_zero_right hr) (pow_ne_zero _ levelScale_ne_zero))
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))

end Level23
