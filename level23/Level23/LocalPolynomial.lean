module
public import Level23.LocalHaar
public import Level23.AdelicCorrespondence

/-! Local Euler polynomials determined by the unitary vector and the local centre. -/
@[expose] public section
open NumberField MeasureTheory Polynomial OMA.P_mo_398280_R1_H4
open scoped Classical
namespace Level23.Adelic.Orbit
open Automorphic
noncomputable section

variable (B : Automorphic.Form) (p : Nat.Primes)

def localPolynomial : ℂ[X] :=
  let v := Rat.HeightOneSpectrum.primesEquiv.symm p
  1 - C (localTrace v B) * X + C (centralCoeff v) * X^2

theorem local_polynomial (x : G A) : localPolynomial B p = denominator p x := by
  simp only [localPolynomial,denominator,localTrace_eq,heckeCoeff_eq,prime,Equiv.apply_symm_apply]

theorem local_artin (Q : Ideal (𝓞 Artin.K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p.val : ℤ)})] {g : Artin.G}
    (hg : IsArithFrobAt ℤ g Q) {d : ℕ} (T : (Fin d → ℂ) →ₗ[ℂ] Artin.V)
    (M : Matrix (Fin d) (Fin d) ℂ)
    (hi : Function.Injective T) (hf : ∀ v, Artin.Fixed Q v ↔ ∃ z, T z = v)
    (he : ∀ z, Artin.rho g (T z) = T (M.mulVec z)) :
    localPolynomial B p = M.charpolyRev := by
  rw [local_polynomial B p 1,denominator_artin p 1 Q hg T M hi hf he]

open Artin Artin.CubicInduction in
theorem local_idele {ξ : Idelic.C D →ₜ* ℂ}
    (hu : Idelic.Unramified D ξ) (hne : ξ ≠ 1) :
    localPolynomial B p = ∏ U ∈ above p,
      (1 - C (frobValue ξ U) * X ^ U.asIdeal.inertiaDeg ℤ) := by
  rw [local_polynomial B p 1,denominator_idele p 1 hu hne]

def localL (s : ℂ) (q : Nat.Primes) : ℂ :=
  ((localPolynomial B q).eval ((q.val : ℂ) ^ (-s)))⁻¹

theorem local_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (localL B s)
      (Artin.completed s / ((23 : ℂ) ^ (s / 2) * (Complex.Gammaℝ s * Complex.Gammaℝ (s+1)))) := by
  rw [show localL B s = productAt 1 s by
    funext q; rw [localL,productAt,local_polynomial B q 1]]
  exact completed_product 1 hs

end
end Level23.Adelic.Orbit
