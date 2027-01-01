module
public import Level23.LocalFormula
public import Level23.PlaceNormal

/-! A recipe using the cubic at p for the entire local cyclic coefficient. -/
@[expose] public section
open NumberField IsDedekindDomain OMA.P_mo_398280_R1_H4
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Orbit
open Automorphic
noncomputable section

variable (v : Place) (B : Automorphic.Form)
local instance (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

def localAnswer : ℕ → ℂ
  | 0 => 1
  | 1 => (prime v : ℂ) * rootTerm v 1 / (degreeP v * sqrtP v ^ 1)
  | n+2 => ((prime v : ℂ) * rootTerm v (n+2) -
      (if v = place23 then 0 else 1) * Classical.character (prime v) * rootTerm v n) /
      (degreeP v * sqrtP v ^ (n+2))

theorem radial_formula (n : ℕ) : radial v B n = localAnswer v n := by
  match n with
  | 0 => exact radial_zero v B
  | 1 =>
    rw [localAnswer,rootTerm_eq,pow_one (prime v),eq_div_iff (scale_ne v 1),mul_comm]
    exact scaled_one v B
  | n+2 =>
    rw [localAnswer,eq_div_iff (scale_ne v (n+2)),mul_comm]
    exact scaled_formula v B n

theorem bad_root (n : ℕ) : rootTerm place23 n = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rw [rootTerm_eq,pow_zero,e_one,Int.cast_one]
  | one => rw [rootTerm_eq,pow_one,prime23,ramified.1,Int.cast_one]
  | more n h k =>
    rw [rootTerm_step,prime23,ramified.1,Int.cast_one,h,k]
    have hc : Classical.character ((23 : ℕ) : ZMod 23) = 0 := by
      change (chi23Val ((23 : ℕ) : ZMod 23) : ℂ) = _
      rw [show chi23Val ((23 : ℕ) : ZMod 23) = 0 by decide,Int.cast_zero]
    rw [hc,one_mul,zero_mul,sub_zero]

theorem bad_answer (n : ℕ) : localAnswer place23 n = ((Real.sqrt 23 : ℂ)⁻¹)^n := by
  match n with
  | 0 => rw [localAnswer,pow_zero]
  | 1 | n+2 =>
    simp only [localAnswer,bad_root,degreeP,sqrtP,prime23,ite_true,zero_mul,sub_zero,
      add_zero,mul_one,Nat.cast_ofNat,inv_pow]
    rw [← one_div,div_eq_div_iff (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by norm_num)),one_mul]

structure Coordinates (g : G (localRing v)) where
  unit : (v.adicCompletion ℚ)ˣ
  distance : ℕ
  left : levelP v
  right : levelP v
  rev : Bool
  swap : Bool
  bad : rev = true ∨ swap = true → v = place23
  factor : g = left.val *
    (if rev then (scalar2 (toPadic v unit) * diagN v distance)⁻¹
    else scalar2 (toPadic v unit) * diagN v distance) * switchP v swap * right.val

theorem coordinates_exist (g : G (localRing v)) : Nonempty (Coordinates v g) := by
  obtain ⟨r,n,k,l,i,j,h,e⟩ := normalP g
  exact ⟨⟨r,n,k,l,i,j,h,e⟩⟩

def answer {g : G (localRing v)} (d : Coordinates v g) : ℂ :=
  if d.swap then 0 else
    let x := omegaP v d.unit * localAnswer v d.distance
    if d.rev then conj x else x

theorem coefficient_answer (g : G (localRing v)) (d : Coordinates v g) :
    B.localCoeff v g = answer v d := by
  have he := B.coeff_normal d.unit d.distance d.left d.right d.rev d.swap d.bad
  have eq := radial_formula v B d.distance
  unfold radial diagN at eq
  rw [eq] at he
  exact (congrArg (B.localCoeff v) d.factor).trans he

def finiteAnswer (g : G (localRing v)) : ℂ :=
  answer v (Classical.choice (coordinates_exist v g))

theorem coefficient_finite (g : G (localRing v)) :
    B.localCoeff v g = finiteAnswer v g := coefficient_answer v B g _

theorem answer_independent (g : G (localRing v)) (c d : Coordinates v g) :
    answer v c = answer v d := by
  rw [← coefficient_answer v petersson g c,← coefficient_answer v petersson g d]

end
end Level23.Adelic.Orbit
