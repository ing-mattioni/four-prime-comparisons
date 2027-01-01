module
public import Level23.SplZetaClass

/-! The Brauer relation, including the prime denominators, all ideal
coefficients, both half-plane identities and their continuations.
No division by a zeta function is needed. -/
@[expose] public section
open NumberField Complex Filter Topology Level23.Reciprocity
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section

open Polynomial in
def primeIdealPolynomial (K : Type) [Field K] [NumberField K] (p : ℕ) : ℤ[X] :=
  ∏ I ∈ IdealSieve.above K p, (1 - X ^ I.inertiaDeg ℤ : ℤ[X])

/-- The arithmetic function counts ideals at positive arguments.
Dirichlet convolution ignores the norm-zero ideal. -/
def idealsFn (K : Type) [Field K] [NumberField K] : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ))

variable (m : Parameter)

open Polynomial in
theorem brauer_prime (p : ℕ) [Fact p.Prime] :
    primeIdealPolynomial (L m) p * (1-X)^2 =
      primeIdealPolynomial (E m) p * primeIdealPolynomial (Geom.F m) p ^ 2 := by
  simp only [primeIdealPolynomial,splitting_ideal_factor,quadratic_ideal_factor,cubic_ideal_factor]
  ring

theorem ideals_splitting : idealsFn (L m) = coefficients m := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  simpa only [idealsFn,toArithmeticFunction,ArithmeticFunction.coe_mk,ite_eq_right hn] using
    splitting_count m n (Nat.pos_of_ne_zero hn)

theorem ideals_quadratic : idealsFn (E m) = constantSequence * characterSequence m := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  simpa only [idealsFn,toArithmeticFunction,ArithmeticFunction.coe_mk,ite_eq_right hn] using
    count_by_expansion (E m) _ (quadratic_inverse m) (quadratic_multiplicative m) n
      (Nat.pos_of_ne_zero hn)

theorem ideals_cubic : idealsFn (Geom.F m) = constantSequence * planeSequence m := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  have he : (Nat.card {I : Ideal (𝓞 (Geom.F m)) // Ideal.absNorm I = n} : ℂ) =
      ∑ d ∈ n.divisors, (fourier m (disc m) d : ℂ) := by
    exact_mod_cast cubic_ideal_count m n (Nat.pos_of_ne_zero hn)
  rw [← one_convolution_apply (fun d => (fourier m (disc m) d : ℂ))] at he
  simpa only [idealsFn,constantSequence,planeSequence,LSeries.convolution,toArithmeticFunction,
    ArithmeticFunction.coe_mk,ite_eq_right hn] using he

theorem brauer_coefficients :
    idealsFn (L m) * constantSequence ^ 2 = idealsFn (E m) * idealsFn (Geom.F m) ^ 2 := by
  rw [ideals_splitting,ideals_quadratic,ideals_cubic,coefficients]
  ring

theorem quadratic_completed_dedekind {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s * signCompleted m s = dedekindScale (E m) s * dedekindZeta (E m) s := by
  rw [quadratic_dedekind m hs]
  exact (quadratic_continues m).completion s hs

theorem brauer_continuations (s : ℂ) :
    splittingZeta m s * riemannZeta s ^ 2 = (riemannZeta s * signL m s) * fieldZeta m s ^ 2 ∧
    splittingCompleted m s * completedRiemannZeta s ^ 2 =
      (completedRiemannZeta s * signCompleted m s) * fieldCompleted m s ^ 2 := by
  simp only [splittingZeta,splittingCompleted,fieldZeta,fieldCompleted]
  constructor <;> ring

variable {m} (h : System m)

include h

theorem brauer_dedekind {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (L m) s * riemannZeta s ^ 2 =
      dedekindZeta (E m) s * dedekindZeta (Geom.F m) s ^ 2 := by
  rw [splitting_dedekind h hs,quadratic_dedekind m hs,h.cubicZeta.factorization _ hs]
  exact (brauer_continuations m s).1

theorem brauer_completed {s : ℂ} (hs : 1 < s.re) :
    (dedekindScale (L m) s * dedekindZeta (L m) s) * completedRiemannZeta s ^ 2 =
      (dedekindScale (E m) s * dedekindZeta (E m) s) *
        (dedekindScale (Geom.F m) s * dedekindZeta (Geom.F m) s) ^ 2 := by
  rw [← splitting_completed_dedekind h hs,← quadratic_completed_dedekind m hs,
    ← h.cubicZeta.completed_ideals hs]
  exact (brauer_continuations m s).2

end
end Level23.Artin.CubicFamily.Split
