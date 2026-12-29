import Level23
import ERHProof

/-! Specialization of the proof by the authors of openai/math (family 384).
The proof is checked separately, as described in README.md. -/

namespace Level23

theorem cubic_ERH : ExtendedRiemannHypothesis CubicField.F :=
  ERH34.OAI.NumberTheory.ERH.extended_riemann_hypothesis CubicField.F

theorem cubicZeta_critical_line {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hz : cubicZeta s = 0) : s.re = 1 / 2 :=
  cubic_ERH cubicZeta cubic_isDedekindZeta s h₀ h₁ hz

theorem completedL_critical_line {s : ℂ} (hz : completedL s = 0) : s.re = 1 / 2 :=
  completedL_critical_line_of_ERH cubic_ERH hz

theorem Artin.completed_critical_line {s : ℂ} (hz : Artin.completed s = 0) : s.re = 1 / 2 :=
  completedL_critical_line ((mul_eq_zero.mp hz).resolve_left (by norm_num))

theorem etaL_zero_classification {s : ℂ} (hz : etaL s = 0) :
    (∃ n : ℕ, s = -(n : ℂ) ∧ deriv etaL s ≠ 0) ∨ s.re = 1 / 2 :=
  etaL_zero_classification_of_ERH cubic_ERH hz

end Level23

#print axioms ERH34.OAI.NumberTheory.ERH.extended_riemann_hypothesis
#print axioms Level23.cubic_ERH
#print axioms Level23.cubicZeta_critical_line
#print axioms Level23.completedL_critical_line
#print axioms Level23.Artin.completed_critical_line
#print axioms Level23.etaL_zero_classification
