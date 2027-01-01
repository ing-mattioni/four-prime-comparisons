module
public import Level23.SplZetaBrauer

/-! The three zeta functions attached to the S₃ extension. -/
@[expose] public section
open NumberField NumberField.InfinitePlace NumberField.Units Complex Filter Topology
open Level23.Reciprocity
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section

variable {m : Parameter} (h : System m)

include h in
theorem brauer_germs {Z₆ Z₂ Z₃ Λ₆ Λ₂ Λ₃ : ℂ → ℂ}
    (hz₆ : Meromorphic Z₆) (hz₂ : Meromorphic Z₂) (hz₃ : Meromorphic Z₃)
    (hl₆ : Meromorphic Λ₆) (hl₂ : Meromorphic Λ₂) (hl₃ : Meromorphic Λ₃)
    (hZ₆ : ∀ s : ℂ, 1 < s.re → Z₆ s = dedekindZeta (L m) s)
    (hZ₂ : ∀ s : ℂ, 1 < s.re → Z₂ s = dedekindZeta (E m) s)
    (hZ₃ : ∀ s : ℂ, 1 < s.re → Z₃ s = dedekindZeta (Geom.F m) s)
    (hΛ₆ : ∀ s : ℂ, 1 < s.re → Λ₆ s = dedekindScale (L m) s * Z₆ s)
    (hΛ₂ : ∀ s : ℂ, 1 < s.re → Λ₂ s = dedekindScale (E m) s * Z₂ s)
    (hΛ₃ : ∀ s : ℂ, 1 < s.re → Λ₃ s = dedekindScale (Geom.F m) s * Z₃ s)
    (s : ℂ) :
    Z₆ * riemannZeta ^ 2 =ᶠ[𝓝[≠] s] Z₂ * Z₃ ^ 2 ∧
    Λ₆ * completedRiemannZeta ^ 2 =ᶠ[𝓝[≠] s] Λ₂ * Λ₃ ^ 2 := by
  constructor
  · apply Reciprocity.identity (hz₆.mul zeta_meromorphic.pow) (hz₂.mul hz₃.pow) (b := 1)
    intro z hz
    simp only [Pi.mul_apply,Pi.pow_apply,hZ₆ _ hz,hZ₂ _ hz,hZ₃ _ hz]
    exact brauer_dedekind h hz
  · apply Reciprocity.identity (hl₆.mul completed_zeta_meromorphic.pow) (hl₂.mul hl₃.pow) (b := 1)
    intro z hz
    simp only [Pi.mul_apply,Pi.pow_apply,hΛ₆ _ hz,hΛ₂ _ hz,hΛ₃ _ hz,hZ₆ _ hz,hZ₂ _ hz,hZ₃ _ hz]
    exact brauer_completed h hz

open Polynomial in
structure SplittingZeta (m : Parameter) : Prop where
  discriminant : (NumberField.discr (L m)).natAbs = level m ^ 3
  signature : nrRealPlaces (L m) = 0 ∧ nrComplexPlaces (L m) = 3
  units : torsionOrder (L m) = 2 ∧ torsionOrder (E m) = 2 ∧ regulator (E m) = 1
  finite : ∀ p : ℕ, ∀ [Fact p.Prime], primeIdealPolynomial (L m) p =
    (1-X)*(1-C (detTerm m (disc m) p)*X)*explicitEuler m (disc m) p ^ 2
  infinity : ∀ s, dedekindScale (L m) s = ((↑(Real.sqrt (level m)) : ℂ) ^ s * Gammaℂ s)^3
  ideals : ∀ n : ℕ, 0 < n →
    (Nat.card {I : Ideal (𝓞 (L m)) // Ideal.absNorm I = n} : ℂ) = coefficients m n
  quadratic : ∀ n : ℕ, 0 < n →
    (Nat.card {I : Ideal (𝓞 (E m)) // Ideal.absNorm I = n} : ℂ) =
      ∑ d ∈ n.divisors, nebentypus (disc m) d
  cubic : CubicZeta m
  series : ∀ s : ℂ, 1 < s.re →
    LSeriesHasSum (fun n => Nat.card {I : Ideal (𝓞 (L m)) // Ideal.absNorm I = n}) s
      (splittingZeta m s)
  ordinary : ∀ s : ℂ, 1 < s.re → dedekindZeta (L m) s =
    (riemannZeta s * signL m s) * ordinary m (disc m) (level m) s ^ 2
  completed : ∀ s : ℂ, 1 < s.re →
    splittingCompleted m s = dedekindScale (L m) s * dedekindZeta (L m) s
  continuation : (splittingFactors m).Continues (splittingZeta m) (splittingCompleted m)
  reflection : ∀ s, splittingCompleted m (1-s) = splittingCompleted m s
  brauer_local : ∀ p : ℕ, ∀ [Fact p.Prime], primeIdealPolynomial (L m) p * (1-X)^2 =
    primeIdealPolynomial (E m) p * primeIdealPolynomial (Geom.F m) p ^ 2
  brauer_counts : idealsFn (L m) * constantSequence ^ 2 = idealsFn (E m) * idealsFn (Geom.F m) ^ 2
  brauer : ∀ s : ℂ, 1 < s.re → dedekindZeta (L m) s * riemannZeta s ^ 2 =
    dedekindZeta (E m) s * dedekindZeta (Geom.F m) s ^ 2
  resolvent : ∀ s : ℂ, 1 < s.re → dedekindZeta (E m) s = riemannZeta s * signL m s
  resolvent_continuation : (quadraticFactors m).Continues (riemannZeta * signL m)
    (completedRiemannZeta * signCompleted m)
  quadratic_special : signL m 1 = ((Real.pi * classNumber (E m) / Real.sqrt (level m) : ℝ) : ℂ)
  residue : Tendsto (fun s : ℂ => (s-1) * splittingZeta m s) (𝓝[≠] 1)
    (𝓝 (dedekindZeta_residue (L m) : ℂ))
  special : signL m 1 * CubicFamily.ordinary m (disc m) (level m) 1 ^ 2 =
    (dedekindZeta_residue (L m) : ℂ)
  class_numbers : regulator (L m) * classNumber (L m) =
    classNumber (E m) * (regulator (Geom.F m) * classNumber (Geom.F m))^2

include h in
theorem splitting_zeta : SplittingZeta m :=
  ⟨Geom.splitting_discriminant m,splitting_signature m,
    ⟨splitting_torsion m,quadratic_torsion m,quadratic_regulator m⟩,
    splitting_ideal_factor m,splitting_scale m,splitting_count m,quadratic_count m,
    h.cubicZeta,fun _ => splitting_series h,fun _ => splitting_dedekind h,
    fun _ => splitting_completed_dedekind h,splitting_continues h,splitting_reflection h,
    brauer_prime m,brauer_coefficients m,fun _ => brauer_dedekind h,fun _ => quadratic_dedekind m,
    quadratic_continues m,quadratic_value_one m,splitting_residue h,splitting_value_one h,
    class_number_relation h⟩

end
end Level23.Artin.CubicFamily.Split
