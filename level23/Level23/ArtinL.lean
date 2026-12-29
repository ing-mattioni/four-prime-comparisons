module
public import Level23.ArtinDeterminant
public import Level23.PrimeProduct
public import Level23.Continuation

/-!
The Artin Euler product is defined from Frobenius matrices alone. A local
model chooses a prime, a lift and coordinates on the inertia invariants.
Neither the eta coefficients nor a polynomial identity enters its definition.
-/

@[expose] public section

open NumberField
namespace Level23.Artin
noncomputable section

/-- Data for a single factor of the Artin product of the standard
representation of the cubic, on its finite Galois quotient. -/
structure LocalModel (p : Nat.Primes) where
  place : Ideal (𝓞 K)
  maximal : place.IsMaximal
  above : place.LiesOver (Ideal.span {(p.val : ℤ)})
  frob : G
  arith : IsArithFrobAt ℤ frob place
  d : ℕ
  basisMap : (Fin d → ℂ) →ₗ[ℂ] V
  mat : Matrix (Fin d) (Fin d) ℂ
  inj : Function.Injective basisMap
  image : ∀ v, Fixed place v ↔ ∃ x, basisMap x = v
  action : ∀ x, rho frob (basisMap x) = basisMap (mat.mulVec x)

/-- A family exists with the expected drop in dimension at the ramified prime. -/
theorem models_exist :
    ∃ D : ∀ p : Nat.Primes, LocalModel p, ∀ p, (D p).d = if p.val = 23 then 1 else 2 := by
  have h (p : Nat.Primes) : ∃ d : LocalModel p, d.d = if p.val = 23 then 1 else 2 := by
    have : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨Q,hQ,hp,g,hg,⟨B,M,hi,hf,he,_⟩,_⟩ := correspondence p.val
    exact ⟨⟨Q,hQ,hp,g,hg,_,B,M,hi,hf,he⟩, rfl⟩
  exact Classical.axiomOfChoice h

/-- The denominator at a complex argument s. -/
def LocalModel.denominator {p : Nat.Primes} (D : LocalModel p) (s : ℂ) : ℂ :=
  Matrix.det (1 - (p.val : ℂ) ^ (-s) • D.mat)

theorem LocalModel.denominator_eq {p : Nat.Primes} (D : LocalModel p) (s : ℂ) :
    D.denominator s = primeDenom p.val ((p.val : ℂ) ^ (-s)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have := D.maximal
  have := D.above
  rw [LocalModel.denominator, ← eval_rev_det,
    local_matrix_charpoly p.val D.place D.arith D.basisMap D.mat D.inj D.image D.action]
  rfl

theorem LocalModel.denominator_ne_zero {p : Nat.Primes} (D : LocalModel p) {s : ℂ}
    (hs : 1 < s.re) : D.denominator s ≠ 0 := by
  rw [D.denominator_eq]
  exact primeDenom_ne_zero hs p.val p.property

/-- Convergence over finite subsets of all primes, for every family of local data. -/
theorem euler_product (D : ∀ p : Nat.Primes, LocalModel p) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p ↦ ((D p).denominator s)⁻¹) (etaL s) := by
  simp_rw [LocalModel.denominator_eq, etaL_eq_series hs]
  exact eta_euler_product hs

/-- The particular Artin Euler product of the cubic has a unique entire
continuation, independently of all choices in its local determinants. -/
theorem entire_continuation (D : ∀ p : Nat.Primes, LocalModel p) :
    ∃! g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun p ↦ ((D p).denominator s)⁻¹) (g s) := by
  refine ⟨etaL, ⟨etaL_entire, fun _ hs ↦ euler_product D hs⟩, ?_⟩
  intro g h
  refine etaL_unique g h.1 fun s hs ↦ ?_
  exact ((h.2 s hs).unique (euler_product D hs)).trans (etaL_eq_series hs)

end
end Level23.Artin
