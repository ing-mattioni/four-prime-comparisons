module
public import Level23.PSCharClass
public import Level23.LocalPolynomial

/-! Local Euler factors of the two inducing characters. A ramified character
contributes the constant polynomial 1. Both orders give the same answer at
every place, including the place over 23. -/
@[expose] public section
open NumberField Polynomial OMA.P_mo_398280_R1_H4
open scoped Classical
namespace Level23.Adelic.Principal
open Automorphic
noncomputable section

local instance instPrimePSEuler (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable {v : Place}

def trivialOnUnits (χ : (localRing v)ˣ →* ℂ) : Prop :=
  ∀ t : (localRing v)ˣ, ‖t.val‖ = 1 → χ t = 1

def charEuler (χ : (localRing v)ˣ →* ℂ) : ℂ[X] :=
  if trivialOnUnits χ then 1 - C (χ (uniformizer v)) * X else 1

namespace Param
variable (P : Param v)

/-- true selects the opposite ordering of the same two characters. -/
def ordered (swapped : Bool) : ((localRing v)ˣ →* ℂ) × ((localRing v)ˣ →* ℂ) :=
  if swapped then (P.second,P.first) else (P.first,P.second)

def inducingEuler (swapped : Bool) : ℂ[X] :=
  charEuler (P.ordered swapped).1 * charEuler (P.ordered swapped).2

theorem order_independent (swapped : Bool) :
    P.inducingEuler swapped = charEuler P.first * charEuler P.second := by
  cases swapped <;> simp [inducingEuler,ordered,mul_comm]

theorem bad_euler (Q : Param place23) (swapped : Bool) :
    Q.inducingEuler swapped = 1 - X := by
  rw [Q.order_independent,charEuler,charEuler,trivialOnUnits,trivialOnUnits,ite_eq_left Q.first_unit,
    ite_eq_right Q.ramified_conductor.2,Q.ramified.1,MonoidHom.one_apply,map_one,one_mul,mul_one]

theorem inducingEuler_eq (swapped : Bool) :
    P.inducingEuler swapped =
      1 - C (e (prime v) : ℂ) * X + C (centralCoeff v) * X ^ 2 := by
  rw [P.order_independent,charEuler,charEuler,trivialOnUnits,trivialOnUnits,ite_eq_left P.first_unit,
    centralCoeff,unitTrivial_iff,omega_prime]
  by_cases hv : v = place23
  · have hh := P.trace
    rw [ite_eq_left hv,add_zero] at hh
    rw [ite_eq_right (not_iff_not.mpr P.second_conductor |>.mpr (not_not.mpr hv)),ite_eq_right (not_not.mpr hv),
      hh,map_zero,zero_mul,add_zero,mul_one]
  have hs := P.trace
  have hd := P.determinant
  rw [ite_eq_right hv] at hs hd
  rw [ite_eq_left (P.second_unit hv),ite_eq_left hv,ite_eq_right hv,← hs,← hd,map_add,map_mul]
  ring

theorem inducingEuler_hecke (swapped : Bool) (B : Automorphic.Form) :
    P.inducingEuler swapped = Orbit.localPolynomial B (Rat.HeightOneSpectrum.primesEquiv v) := by
  rw [inducingEuler_eq,Orbit.localPolynomial]
  simp only [Equiv.symm_apply_apply,Orbit.localTrace_eq]

theorem inducingEuler_eta (swapped : Bool) :
    P.inducingEuler swapped = (etaEuler (prime v)).map (Int.castRingHom ℂ) := by
  rw [inducingEuler_hecke _ _ petersson,Orbit.local_polynomial _ _ 1,denominator_eq]

theorem inducingEuler_artin (swapped : Bool) (Q : Ideal (𝓞 Artin.K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(prime v : ℤ)})] {g : Artin.G}
    (hg : IsArithFrobAt ℤ g Q) {d : ℕ} (T : (Fin d → ℂ) →ₗ[ℂ] Artin.V)
    (M : Matrix (Fin d) (Fin d) ℂ)
    (hi : Function.Injective T) (hf : ∀ w, Artin.Fixed Q w ↔ ∃ z, T z = w)
    (he : ∀ z, Artin.rho g (T z) = T (M.mulVec z)) :
    P.inducingEuler swapped = M.charpolyRev := by
  rw [P.inducingEuler_eta,Artin.local_matrix_charpoly (prime v) Q hg T M hi hf he]

open Artin Artin.CubicInduction in
theorem inducingEuler_idele (swapped : Bool) {ξ : Idelic.C D →ₜ* ℂ}
    (hu : Idelic.Unramified D ξ) (hne : ξ ≠ 1) :
    P.inducingEuler swapped = ∏ U ∈ above (Rat.HeightOneSpectrum.primesEquiv v),
      (1 - C (frobValue ξ U) * X ^ U.asIdeal.inertiaDeg ℤ) := by
  rw [P.inducingEuler_hecke _ petersson,Orbit.local_idele petersson _ hu hne]

end Param

def inducingL (F : ∀ v, Param v) (swapped : Place → Bool) (s : ℂ) (p : Nat.Primes) : ℂ :=
  let v := Rat.HeightOneSpectrum.primesEquiv.symm p
  (((F v).inducingEuler (swapped v)).eval ((p.val : ℂ) ^ (-s)))⁻¹

theorem inducing_product (F : ∀ v, Param v) (swapped : Place → Bool)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (inducingL F swapped s)
      (Artin.completed s / ((23 : ℂ) ^ (s / 2) * (Complex.Gammaℝ s * Complex.Gammaℝ (s+1)))) := by
  rw [show inducingL F swapped s = Orbit.localL petersson s by
    funext p
    simp only [inducingL,Param.inducingEuler_hecke _ _ petersson,Equiv.apply_symm_apply,
      Orbit.localL]]
  exact Orbit.local_product petersson hs

end
end Level23.Adelic.Principal
