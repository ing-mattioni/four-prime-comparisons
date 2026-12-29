module
public import Level23.CubicBoundary

/-!
The precise statement of the extended Riemann hypothesis used here follows
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1 in
lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean.
No boundary nonvanishing hypothesis is needed. The only external input is
the assertion about zeros of the cubic Dedekind zeta function in the open
critical strip.
-/

@[expose] public section

namespace Level23

def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

theorem cubic_isDedekindZeta : IsDedekindZeta CubicField.F cubicZeta := by
  refine ⟨?_, fun _ hs ↦ cubicZeta_eq hs⟩
  intro s hs
  exact (cubicZeta_regular (s := s) hs).differentiableWithinAt

theorem etaL_zero_transfer {s : ℂ} (hz : etaL s = 0) : cubicZeta s = 0 := by
  rw [cubicZeta, hz, mul_zero]

/-- Every zero of the completion transfers to a zero in the open strip
of the analytic continuation of the cubic Dedekind zeta function. -/
theorem completedL_zero_transfer {s : ℂ} (hz : completedL s = 0) :
    0 < s.re ∧ s.re < 1 ∧ cubicZeta s = 0 := by
  obtain ⟨h₀,h₁⟩ := completedL_zero_in_open_strip hz
  exact ⟨h₀, h₁, etaL_zero_transfer (etaL_zero_iff.mpr (.inr hz))⟩

theorem completedL_critical_line_of_ERH (h : ExtendedRiemannHypothesis CubicField.F)
    {s : ℂ} (hz : completedL s = 0) : s.re = 1 / 2 := by
  obtain ⟨h₀, h₁, hZ⟩ := completedL_zero_transfer hz
  exact h cubicZeta cubic_isDedekindZeta s h₀ h₁ hZ

theorem etaL_zero_classification_of_ERH (h : ExtendedRiemannHypothesis CubicField.F)
    {s : ℂ} (hz : etaL s = 0) :
    (∃ n : ℕ, s = -(n : ℂ) ∧ deriv etaL s ≠ 0) ∨ s.re = 1 / 2 := by
  rcases etaL_zero_iff.mp hz with ⟨n, rfl⟩ | he
  · exact .inl ⟨n, rfl, (etaL_trivial_simple n).2⟩
  · exact .inr (completedL_critical_line_of_ERH h he)

end Level23
