module
public import Level23.CellProduct
public import Level23.CellGeneral

/-! Ordinary and completed zeta functions of the three projective families.
The half-plane description involves the point counts and the ideal series.
The analytic assertions use the v1.22 families of actual automorphic forms. -/
@[expose] public section
open NumberField Polynomial Complex Filter Topology
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split Reciprocity Adelic.Uniform

theorem standard_denominator (B : Type) [Field B] [NumberField B]
    (D : Factors) (he : ∀ p : Nat.Primes,
      D.poly p = (primeIdealPolynomial B p.val).map (Int.castRingHom ℂ)) (r : ℕ) (p : Nat.Primes) :
    (cells r D).poly p = General.denominator B p r := by
  let S := IdealSieve.above B p.val
  have ha : primeIdealPolynomial B p.val =
      ∏ I : General.primes B p, (1 - X ^ General.degree B p I : ℤ[X]) :=
    (Finset.prod_attach S (fun I => (1 - X ^ I.inertiaDeg ℤ : ℤ[X]))).symm
  simp only [cells,tate,he,ha,General.denominator]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  change compRingHom (C ((p.val : ℂ)^j) * X)
    (Polynomial.mapRingHom (Int.castRingHom ℂ) _) = _
  rw [map_prod,map_prod]
  have hx : compRingHom (C ((p.val : ℂ)^j) * X) (Polynomial.mapRingHom (Int.castRingHom ℂ) X) =
      C ((p.val : ℂ)^j) * X := by
    change ((X : ℤ[X]).map (Int.castRingHom ℂ)).comp _ = _
    rw [Polynomial.map_X,X_comp]
  simp only [map_sub,map_one,map_pow]
  simp only [← map_pow (C : ℂ →+* ℂ[X])]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [hx]

structure ProjectiveZeta (B : Type) [Field B] [NumberField B] (r : ℕ)
    (D : Factors) (Z Λ : ℂ → ℂ) : Prop where
  from_counts : ∀ p : Nat.Primes, ∀ P : Polynomial ℂ,
    Projective.localZeta (General.pointCount B p r) * (P : PowerSeries ℂ) = 1 ↔ P = D.poly p
  series : ∀ s : ℂ, r + 1 < s.re → Z s = shifts r (dedekindZeta B) s
  continuation : Continuation r D Z Λ
  reflection : ∀ s : ℂ, Λ (r+1-s) = Λ s
  unique : ∀ f g, Continuation r D f g → normal f = normal Z ∧ normal g = normal Λ

theorem projective_zeta (B : Type) [Field B] [NumberField B]
    {D : Factors} {Z Λ : ℂ → ℂ} (h : D.Continues Z Λ)
    (he : ∀ p : Nat.Primes, D.poly p = (primeIdealPolynomial B p.val).map (Int.castRingHom ℂ))
    (hf : ∀ s, Λ (1-s) = Λ s)
    (hs : ∀ s : ℂ, 1 < s.re → dedekindZeta B s = Z s) (r : ℕ) :
    ProjectiveZeta B r (cells r D) (shifts r Z) (shifts r Λ) := by
  have hc := cells_continues h r
  refine ⟨?_,?_,hc,reflection hf r,fun _ _ h' => unique h' hc⟩
  · intro p P
    rw [standard_denominator B D he]
    exact General.unique_denominator B p r P
  · intro s h'
    exact Finset.prod_congr rfl fun j hj => (hs _ (right_region h' hj)).symm

variable {m : Parameter} (h : System m) (r : ℕ)

theorem resolvent_zeta (m : Parameter) :
    ProjectiveZeta (E m) r (cells r (quadraticFactors m))
      (shifts r (riemannZeta * signL m)) (shifts r (completedRiemannZeta * signCompleted m)) :=
  projective_zeta _ (quadratic_continues m) (fun _ => rfl) (quadratic_reflection m)
    (fun _ hs => quadratic_dedekind m hs) r

include h in
theorem cubic_zeta :
    ProjectiveZeta (Geom.F m) r (cells r (fieldFactors m))
      (shifts r (fieldZeta m)) (shifts r (fieldCompleted m)) :=
  projective_zeta _ h.cubicZeta.continuation (fun _ => rfl) h.cubicZeta.reflection
    h.cubicZeta.factorization r

include h in
theorem normal_closure_zeta :
    ProjectiveZeta (L m) r (cells r (splittingFactors m))
      (shifts r (splittingZeta m)) (shifts r (splittingCompleted m)) :=
  projective_zeta _ (splitting_continues h) (fun _ => rfl) (splitting_reflection h)
    (fun _ hs => splitting_dedekind h hs) r

theorem shifts_product {f g a b : ℂ → ℂ}
    (h : ∀ s, f s * g s ^ 2 = a s * b s ^ 2) (s : ℂ) :
    shifts r f s * shifts r g s ^ 2 = shifts r a s * shifts r b s ^ 2 := by
  simp only [shifts,← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => h _

theorem brauer (m : Parameter) (s : ℂ) :
    shifts r (splittingZeta m) s * shifts r riemannZeta s ^ 2 =
      shifts r (riemannZeta * signL m) s * shifts r (fieldZeta m) s ^ 2 ∧
    shifts r (splittingCompleted m) s * shifts r completedRiemannZeta s ^ 2 =
      shifts r (completedRiemannZeta * signCompleted m) s * shifts r (fieldCompleted m) s ^ 2 :=
  ⟨shifts_product r (fun z => (brauer_continuations m z).1) s,
    shifts_product r (fun z => (brauer_continuations m z).2) s⟩

variable (J : Inducing h.datum)

def factorization (π χ ψ : Partner m) (r : ℕ) (Z Λ : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, Z =ᶠ[𝓝[≠] s] shifts r (π.Lfun * χ.Lfun * ψ.Lfun ^ 2) ∧
    Λ =ᶠ[𝓝[≠] s] shifts r (π.completed * χ.completed * ψ.completed ^ 2)

theorem automorphic : factorization (unit m) (central h) (standardModel h J) r
    (shifts r (splittingZeta m)) (shifts r (splittingCompleted m)) := by
  have hc := splitting_continues h
  have ha := product_germs h J hc.ordinary hc.completed
    (fun _ hs => (splitting_dedekind h hs).symm) hc.completion
  exact fun s => ⟨shift_germs (fun z => (ha z).1) r s,shift_germs (fun z => (ha z).2) r s⟩

end
end Level23.Cell
