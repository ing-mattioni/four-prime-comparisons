module
public import Level23.AllPrimes

@[expose] public section

open OMA.P_mo_398280_R1_H4 Polynomial
open scoped Classical
namespace Level23
noncomputable section

/-- The same integral coefficients used in the prime comparison give
the convergent Fourier series of the analytic eta product. -/
theorem eta_series (z : UpperHalfPlane) :
    HasSum (fun n : ℕ ↦ (e n : ℂ) • Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (ModularForm.eta (z : ℂ) * ModularForm.eta (23 * (z : ℂ))) := by
  have h := b_series z
  simp_rw [theta_eta_coeff, theta_eta] at h
  exact h

theorem splitting : SplittingCriterion := comparison_iff.mp all_primes

private theorem square_two : IsSquare (-23 : ZMod 2) := ⟨1, by decide⟩
private theorem chi_two : chi23Val ((2 : ℕ) : ZMod 23) = 1 := by decide
private theorem chi_ramified : chi23Val ((23 : ℕ) : ZMod 23) = 0 := by decide

/-- Identify the quadratic character in the modular transformation law
with the sign determined by the discriminant of the cubic. -/
theorem character_iff {p : ℕ} [hp : Fact p.Prime] (hn : p ≠ 23) :
    chi23Val p = if IsSquare (-23 : ZMod p) then 1 else -1 := by
  by_cases h2 : p = 2
  · subst p
    rw [if_pos square_two]
    exact chi_two
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h0 : (p : ZMod 23) ≠ 0 := fun h ↦ hn
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 23) hp.out).mp
      ((ZMod.natCast_eq_zero_iff p 23).mp h)).symm
  have he : legendreSym 23 p = legendreSym p (-23) := by
    have h := legendreSym.quadratic_reciprocity' h2 (by decide : (23 : ℕ) ≠ 2)
    rw [mul_comm (p / 2) (23 / 2), pow_mul, show (-1 : ℤ) ^ (23 / 2 : ℕ) = -1 by decide] at h
    have h' := legendreSym.at_neg h2 (23 : ℤ)
    rw [ZMod.χ₄_eq_neg_one_pow (hp.out.eq_two_or_odd.resolve_left h2)] at h'
    rw [h, h']
    norm_num
  have hs : ¬ IsSquare (p : ZMod 23) ↔ ¬ IsSquare (-23 : ZMod p) := by
    rw [← legendreSym.eq_neg_one_iff' 23, he]
    simpa using (legendreSym.eq_neg_one_iff p (a := -23))
  simp only [chi23Val, if_neg h0, ← not_iff_not.mp hs, ZMod.euler_criterion 23 h0, show (23:ℕ)/2=11 by decide]

/-- Local denominator by splitting type. At 23 the repeated root
gives the exceptional linear denominator. -/
def cubicEuler (p : ℕ) [Fact p.Prime] : ℤ[X] :=
  if p = 23 then 1 - X else if rootCount p = 3 then (1 - X)^2
  else if rootCount p = 1 then 1 - X^2 else 1 + X + X^2

/-- The weight-one local denominator from the eta coefficient and character. -/
def etaEuler (p : ℕ) : ℤ[X] :=
  1 - C (e p) * X + C (chi23Val p) * X^2

theorem euler_eq (p : ℕ) [hp : Fact p.Prime] : etaEuler p = cubicEuler p := by
  unfold etaEuler cubicEuler
  by_cases hn : p = 23
  · subst p
    rw [ramified.1, chi_ramified]
    simp
  rw [if_neg hn, all_primes, character_iff hn]
  by_cases hs : IsSquare (-23 : ZMod p)
  · rcases split_rootCount hn hs with hr | hr <;> norm_num [hs, hr]
    ring
  · have hr := (inert_prime hs).1
    norm_num [hs, hr]
    ring

end
end Level23
