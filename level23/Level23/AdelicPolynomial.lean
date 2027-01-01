module
public import Level23.HeckeOrbitHaar
public import Level23.AdelicOmega
public import Level23.ArtinDeterminant
public import Level23.Class23Continue
public import Level23.IdelicProduct

/-!
Recover the polynomial directly from the value of the Haar operator and
the action of the centre. Neither coefficient is defined by a root count,
a Fourier coefficient or a polynomial of the Galois representation.
-/
@[expose] public section
open NumberField MeasureTheory Polynomial OMA.P_mo_398280_R1_H4
open scoped Classical
namespace Level23.Adelic
noncomputable section

open Orbit

def unitTrivial (v : Place) : Prop :=
  ∀ r : (v.adicCompletion ℚ)ˣ, ‖pad v r.val‖ = 1 →
    omega (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) = 1

theorem unitTrivial_iff (v : Place) : unitTrivial v ↔ v ≠ place23 := by
  refine ⟨fun h e => ?_,omega_unramified⟩
  subst v
  have he := h (-1) (by simp)
  rw [omega_ramified] at he
  norm_num at he

def centralCoeff (v : Place) : ℂ :=
  if unitTrivial v then omega (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (localPrime v)) else 0

theorem centralCoeff_eq (v : Place) : centralCoeff v = (chi23Val (prime v) : ℂ) := by
  rw [centralCoeff,unitTrivial_iff,omega_prime]
  by_cases hv : v = place23
  · subst v
    rw [ite_eq_right (not_not.mpr rfl),prime23,show chi23Val ((23 : ℕ) : ZMod 23) = 0 by decide]
    simp
  · rw [ite_eq_left hv,ite_eq_right hv]
    rfl

variable (p : Nat.Primes)

/-- This ratio makes sense at every adelic point, since this eta product
has no zero in the upper half-plane. -/
def heckeCoeff (x : G A) : ℂ :=
  (∫ y in support p.val p.property, lift (x * join 1 y) ∂normalized) /
    ((Real.sqrt p.val : ℂ) * lift x)

theorem heckeCoeff_eq (x : G A) : heckeCoeff p x = (e p.val : ℂ) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hn : (Real.sqrt p.val : ℂ) ≠ 0 := by
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  rw [heckeCoeff,haar_eigen,div_eq_iff (mul_ne_zero hn (everywhere_nonzero x)),all_primes]
  push_cast
  ring

def denominator (x : G A) : ℂ[X] := 1 - C (heckeCoeff p x) * X +
  C (centralCoeff (Rat.HeightOneSpectrum.primesEquiv.symm p)) * X ^ 2

theorem denominator_eq (x : G A) :
    denominator p x = (etaEuler p.val).map (Int.castRingHom ℂ) := by
  rw [denominator,heckeCoeff_eq,centralCoeff_eq,prime,Equiv.apply_symm_apply]
  simp [etaEuler]

open Artin Artin.CubicInduction in
theorem denominator_idele (x : G A) {ξ : Idelic.C D →ₜ* ℂ}
    (hu : Idelic.Unramified D ξ) (hne : ξ ≠ 1) :
    denominator p x = ∏ U ∈ above p,
      (1 - C (frobValue ξ U) * X ^ U.asIdeal.inertiaDeg ℤ) := by
  rw [denominator_eq,idelic_polynomial hu hne]

theorem denominator_artin (x : G A) (Q : Ideal (𝓞 Artin.K))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p.val : ℤ)})] {g : Artin.G}
    (hg : IsArithFrobAt ℤ g Q) {d : ℕ} (B : (Fin d → ℂ) →ₗ[ℂ] Artin.V)
    (M : Matrix (Fin d) (Fin d) ℂ)
    (hi : Function.Injective B) (hf : ∀ v, Artin.Fixed Q v ↔ ∃ z, B z = v)
    (he : ∀ z, Artin.rho g (B z) = B (M.mulVec z)) :
    denominator p x = M.charpolyRev := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  rw [denominator_eq,Artin.local_matrix_charpoly p.val Q hg B M hi hf he]

end
end Level23.Adelic
