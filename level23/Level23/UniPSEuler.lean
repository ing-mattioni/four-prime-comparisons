module
public import Level23.UniPSSixth
public import Level23.UniHecke

/-! Local Euler polynomials and conductors of the normalized principal
series compared with the intrinsic arithmetic data of the cubic family. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical
noncomputable section

local instance instPrimeUniPSEuler (w : Level23.Adelic.Place) :
    Fact (Level23.Adelic.prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

namespace Level23.Adelic.Uniform.Datum
variable (D : Datum) (v : Place)

theorem euler_det : letI := D.spec v
    (if bad v then 0 else centre v (uniformizer v)) = D.χ (prime v) := by
  let _ := D.spec v
  by_cases hv : bad v
  · rw [ite_eq_left hv]
    exact (D.χ_zero _ (Rat.HeightOneSpectrum.primesEquiv v).property hv).symm
  rw [ite_eq_right hv]
  exact D.localω_prime v hv

theorem level_exponent : letI := D.spec v
    (if bad v then 1 else 0) = D.N.factorization (prime v) := by
  let _ := D.spec v
  by_cases hv : bad v
  · rw [ite_eq_left hv]
    exact (Nat.factorization_eq_one_of_squarefree D.squarefree
      (Rat.HeightOneSpectrum.primesEquiv v).property hv).symm
  rw [ite_eq_right hv]
  exact (Nat.factorization_eq_zero_of_not_dvd hv).symm

end Level23.Adelic.Uniform.Datum

open Level23.Adelic Level23.Adelic.Uniform
open Level23.Adelic.Principal (charEuler HasExponent)
namespace Level23.Artin.CubicFamily

variable {m : Parameter} (h : System m) (v : Place) (P : @Param v (h.datum.spec v)) (s : Bool)

theorem System.inducing_euler : letI := h.datum.spec v
    charEuler (P.ordered s).1 * charEuler (P.ordered s).2 =
      (explicitEuler m (disc m) (prime v)).map (Int.castRingHom ℂ) := by
  let _ := h.datum.spec v
  rw [P.euler,h.arithmetic.polynomial,h.datum.euler_det]
  rfl

theorem System.inducing_hecke : letI := h.datum.spec v
    charEuler (P.ordered s).1 * charEuler (P.ordered s).2 =
      (heckeFactors m).poly (Rat.HeightOneSpectrum.primesEquiv v) := by
  let _ := h.datum.spec v
  rw [h.inducing_euler,h.arithmetic.polynomial]
  simp only [heckeFactors,h.eigenform.coefficients]

theorem System.inducing_artin (A : ℂ[X])
    (hA : ArtinPolynomial m (Rat.HeightOneSpectrum.primesEquiv v) A) :
    letI := h.datum.spec v
    charEuler (P.ordered s).1 * charEuler (P.ordered s).2 = A :=
  (h.inducing_hecke v P s).trans (h.comparison.determinants _ A hA).symm

theorem System.recognize_iff (χ ψ : (localRing v)ˣ →* ℂ) :
    letI := h.datum.spec v
    ((∀ t, χ t * ψ t = h.datum.localω v t) ∧ charEuler χ * charEuler ψ =
      (explicitEuler m (disc m) (prime v)).map (Int.castRingHom ℂ)) ↔
      ∃ s, (χ,ψ) = P.ordered s := by
  let _ := h.datum.spec v
  rw [← h.inducing_euler v P false,P.euler]
  exact P.recognize_iff χ ψ

theorem System.inducing_conductor (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {((prime v) : ℤ)})] : letI := h.datum.spec v
    ∃ i j : ℕ, HasExponent (P.ordered s).1 i ∧ HasExponent (P.ordered s).2 j ∧
      ((i+j : ℕ) : ℚ) = artinExponent (rep m) Q := by
  let _ := h.datum.spec v
  obtain ⟨i,j,hi,hj,he⟩ := P.exponents s
  refine ⟨i,j,hi,hj,?_⟩
  rw [he,h.datum.level_exponent]
  exact (h.arithmetic.conductor.2 (prime v) Q).2

/-- Independent choices of orientation at every place give the same global product. -/
theorem System.inducing_product (F : ∀ w, @Param w (h.datum.spec w))
    (σ : Place → Bool) (z : ℂ) (hz : 1 < z.re) :
    HasProd (fun p : Nat.Primes =>
      let w : Place := Rat.HeightOneSpectrum.primesEquiv.symm p
      letI := h.datum.spec w
      let c := (F w).ordered (σ w)
      ((charEuler c.1 * charEuler c.2).eval ((p.val : ℂ) ^ (-z)))⁻¹)
      (ordinary m (disc m) (level m) z) := by
  convert h.analytic.product z hz using 1
  funext p
  let w : Place := Rat.HeightOneSpectrum.primesEquiv.symm p
  let _ := h.datum.spec w
  change ((charEuler ((F w).ordered (σ w)).1 * charEuler ((F w).ordered (σ w)).2).eval
    ((p.val : ℂ)^(-z)))⁻¹ = _
  rw [h.inducing_euler]
  have he : Rat.HeightOneSpectrum.primesEquiv w = p := Equiv.apply_symm_apply _ _
  change (denom m (disc m) (Rat.HeightOneSpectrum.primesEquiv w) ((p.val : ℂ)^(-z)))⁻¹ = _
  rw [he]

end Level23.Artin.CubicFamily
end
