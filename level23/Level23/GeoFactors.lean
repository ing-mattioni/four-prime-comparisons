module
public import Level23.UniTheorem

/-! Local data extracted from the representation. The conductor is the
unique positive integer detected by the fixed vectors. At each finite
place the given characters may be any actual smooth model. -/
@[expose] public section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace Level23.Adelic.Uniform
open Principal (LocalChar charEuler HasExponent)
open Reciprocity (Factors)

local instance factGeoFactors (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable (D : Datum)

def AtLevel (N : ℕ) : Prop := 0 < N ∧
  ∀ (v : Place) (n : ℕ), (petersson D).HasVector v n ↔ N.factorization (prime v) ≤ n

theorem level_unique : ∃! N, AtLevel D N := by
  refine ⟨D.N,⟨D.positive,(petersson D).conductor⟩,?_⟩
  rintro N ⟨hp,hN⟩
  apply Nat.factorization_inj hp.ne' D.positive.ne'
  ext p
  by_cases h : p.Prime
  · let v : Place := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,h⟩
    have e : prime v = p := congrArg Subtype.val
      (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,h⟩)
    have he (n) := (hN v n).symm.trans ((petersson D).conductor v n)
    rw [← e]
    exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
  simp [Nat.factorization_eq_zero_of_not_prime _ h]

def conductor := (level_unique D).choose

theorem conductor_eq : conductor D = D.N :=
  ((level_unique D).choose_spec.2 D.N ⟨D.positive,(petersson D).conductor⟩).symm

structure Inducing where
  left : ∀ v, LocalChar v
  right : ∀ v, LocalChar v
  smooth : ∀ v, (petersson D).HasModel v (left v) (right v)

def fromOrder (P : ∀ v, @Param v (D.spec v)) (σ : Place → Bool) : Inducing D where
  left v := letI := D.spec v; ((P v).ordered (σ v)).1
  right v := letI := D.spec v; ((P v).ordered (σ v)).2
  smooth v := (petersson D).smooth_match v (P v) (σ v)

def reference : Inducing D := fromOrder D D.parameter (fun _ => false)

namespace Inducing
variable {D} (J : Inducing D)

def factors : Factors where
  poly p :=
    let v := Rat.HeightOneSpectrum.primesEquiv.symm p
    charEuler (J.left v) * charEuler (J.right v)
  scale s := (↑(Real.sqrt (Uniform.conductor D)) : ℂ) ^ s * WReal.archGamma s

theorem at_place (v : Place) :
    J.factors.poly (Rat.HeightOneSpectrum.primesEquiv v) =
      charEuler (J.left v) * charEuler (J.right v) := by
  exact congrArg (fun w : Place => charEuler (J.left w) * charEuler (J.right w))
    (Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply v)

theorem exponents (v : Place) : ∃ i j : ℕ, HasExponent (J.left v) i ∧
    HasExponent (J.right v) j ∧ i+j = (Uniform.conductor D).factorization (prime v) := by
  let _ := D.spec v
  let P := D.parameter v
  obtain ⟨s,hs⟩ := ((petersson D).all_orders v P _ _).mp (J.smooth v)
  obtain ⟨hl,hr⟩ := Prod.mk.inj hs
  rw [hl,hr,conductor_eq,← D.level_exponent]
  exact P.exponents s

theorem unique_integer (N : ℕ) (hN : N ≠ 0)
    (hv : ∀ v : Place, ∃ i j : ℕ, HasExponent (J.left v) i ∧ HasExponent (J.right v) j ∧
      i+j = N.factorization (prime v)) : N = Uniform.conductor D := by
  apply Nat.factorization_inj hN (by rw [conductor_eq]; exact D.positive.ne')
  ext p
  by_cases hp : p.Prime
  · let v : Place := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
    have e : prime v = p := congrArg Subtype.val
      (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
    obtain ⟨i,j,hi,hj,he⟩ := hv v
    obtain ⟨a,b,ha,hb,hf⟩ := J.exponents v
    rw [e] at he hf
    exact he.symm.trans ((congrArg₂ Nat.add (hi.unique ha) (hj.unique hb)).trans hf)
  simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem polynomial (p : Nat.Primes) : J.factors.poly p =
    1 - C (D.a p.val) * X + C (D.χ p.val) * X ^ 2 := by
  obtain ⟨v,rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).surjective p
  let _ := D.spec v
  let P := D.parameter v
  obtain ⟨s,hs⟩ := ((petersson D).all_orders v P _ _).mp (J.smooth v)
  obtain ⟨hl,hr⟩ := Prod.mk.inj hs
  rw [J.at_place,hl,hr]
  have he := P.euler s
  rw [D.euler_det] at he
  exact he

theorem independent (J' : Inducing D) : J.factors = J'.factors :=
  congrArg₂ Factors.mk (funext fun p => (J.polynomial p).trans (J'.polynomial p).symm) rfl

end Inducing
end Level23.Adelic.Uniform

namespace Level23.Artin.CubicFamily
open Adelic.Uniform Reciprocity
variable {m : Parameter} (h : System m) (J : Inducing h.datum)

theorem System.inducing_factors : J.factors = heckeFactors m := by
  refine congrArg₂ Factors.mk (funext fun p => ?_) (funext fun s => ?_)
  · change J.factors.poly p = _
    rw [J.polynomial]
    simp only [h.eigenform.coefficients]
    rfl
  simp only [conductor_eq,WReal.archGamma_eq]
  rfl

theorem System.artin_factors : galoisFactors m = J.factors := by
  rw [h.inducing_factors]
  exact congrArg₂ Factors.mk (funext h.comparison.finite) (funext h.comparison.infinite)

theorem System.automorphic_continues : J.factors.Continues (ordinary m (disc m) (level m))
    (complete m (disc m) (level m)) := by
  rw [h.inducing_factors]
  exact h.comparison.hecke_cont

end Level23.Artin.CubicFamily
end
