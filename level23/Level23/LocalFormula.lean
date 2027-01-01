module
public import Level23.LocalRecurrence
public import Level23.AllPositive

/-! A closed formula for the normalized local matrix coefficient on
positive diagonal powers. It uses only cubic root counts and the central character. -/
@[expose] public section
open NumberField OMA.P_mo_398280_R1_H4
open scoped Classical
namespace Level23.Adelic.Orbit
open Automorphic
noncomputable section

theorem solve_step (F E : ℕ → ℂ) (a c : ℂ) (e0 : E 0 = 1) (e1 : E 1 = a)
    (fs : ∀ n, F (n+2) = a * F (n+1) - c * F n)
    (es : ∀ n, E (n+2) = a * E (n+1) - c * E n) (n : ℕ) :
    F (n+2) = F 1 * E (n+1) - c * F 0 * E n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [fs 0,e0,e1]
    ring
  | one =>
    rw [fs 1,fs 0,es 0,e0,e1]
    ring
  | more n h k =>
    rw [fs (n+2),k,h,es (n+1),es n]
    ring

variable (v : Place) (B : Automorphic.Form)
local instance (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

def degreeP : ℂ := (prime v : ℂ) + if v = place23 then 0 else 1
def sqrtP : ℂ := (Real.sqrt (prime v) : ℂ)
def scaled (n : ℕ) := degreeP v * sqrtP v ^ n * radial v B n

theorem sqrtP_sq : sqrtP v ^ 2 = (prime v : ℂ) := by
  rw [sqrtP,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

theorem scale_ne (n : ℕ) : degreeP v * sqrtP v ^ n ≠ 0 := by
  have hp := (hpv v).pos
  apply mul_ne_zero
  · unfold degreeP
    split
    · rw [add_zero]
      exact Nat.cast_ne_zero.mpr hp.ne'
    · rw [← Nat.cast_one (R := ℂ),← Nat.cast_add]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  apply pow_ne_zero
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (by exact_mod_cast hp : (0 : ℝ) < prime v)).ne'

theorem scaled_step (n : ℕ) :
    scaled v B (n+2) = (e (prime v) : ℂ) * scaled v B (n+1) -
      Classical.character (prime v) * scaled v B n := by
  have h := radial_step v B n
  unfold scaled
  rw [pow_add,sqrtP_sq,pow_succ]
  unfold sqrtP
  linear_combination degreeP v * (Real.sqrt (prime v) : ℂ) ^ n * h

theorem scaled_one : scaled v B 1 = (prime v : ℂ) * (e (prime v) : ℂ) := by
  rw [scaled,pow_one,mul_comm (degreeP v),mul_assoc]
  change sqrtP v * (((prime v : ℂ) + if v = place23 then 0 else 1) * _) = _
  rw [radial_first]
  change sqrtP v * (sqrtP v * _) = _
  rw [← mul_assoc,← pow_two,sqrtP_sq]

def rootTerm (n : ℕ) : ℂ := (localTerm (rootCount (prime v)) n : ℂ)

theorem rootTerm_eq (n : ℕ) : rootTerm v n = (e (prime v ^ n) : ℂ) := by
  rw [prime_power_explicit]
  rfl

theorem rootTerm_step (n : ℕ) :
    rootTerm v (n+2) = (e (prime v) : ℂ) * rootTerm v (n+1) -
      Classical.character (prime v) * rootTerm v n := by
  rw [rootTerm_eq,rootTerm_eq,rootTerm_eq,prime_power _ (hpv v)]
  push_cast
  rfl

theorem scaled_formula (n : ℕ) :
    scaled v B (n+2) =
      (prime v : ℂ) * rootTerm v (n+2) -
      (if v = place23 then 0 else 1) * Classical.character (prime v) * rootTerm v n := by
  have h := solve_step (scaled v B) (rootTerm v) (e (prime v)) (Classical.character (prime v))
    (by rw [rootTerm_eq,pow_zero,e_one,Int.cast_one])
    (by rw [rootTerm_eq,pow_one]) (scaled_step v B) (rootTerm_step v) n
  rw [h,scaled_one,scaled,pow_zero,mul_one,radial_zero,mul_one,rootTerm_step,degreeP]
  ring

end
end Level23.Adelic.Orbit
