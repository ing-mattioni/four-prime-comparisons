module
public import Level23.HZeroNumerators
public import Level23.HZeroRealizationImage
public import Level23.HZeroRealizationTensor

/-! Separate conditional result in arbitrary weight. The categorical,
Galois, automorphic and analytic inputs are all explicit hypotheses.
This module imports no part of the external gln proof. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits Representation Matrix Complex
open scoped TensorProduct
namespace Level23.LineB
noncomputable section

variable {K V G C P : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

/-- An alternative, scalar-extended endomorphism criterion for the exact
subspace hypothesis of the extraction theorem. -/
theorem part_of_comparison
    {k : Type*} [Field k] [IsAlgClosed k] [Algebra k K]
    {Y : Type*} [Category* Y] [Preadditive Y] [Linear k Y] [HasKernels Y]
    {X : Y} [Simple X] [FiniteDimensional k (X ⟶ X)]
    {W : Type*} [AddCommGroup W] [Module K W] [Nontrivial W]
    (ρ : Representation K G W) [ρ.IsSemisimpleRepresentation]
    (Φ : K ⊗[k] (X ⟶ X) →ₗ[K] IntertwiningMap ρ ρ)
    (hΦ : Φ (1 ⊗ₜ[k] 𝟙 X) = 1) (hs : Function.Surjective Φ)
    {act : G → V →ₗ[K] V} {U : Submodule K V}
    (j : W →ₗ[K] V) (hj : Function.Injective j) (hr : j.range = U)
    (he : ∀ g x, j (ρ g x) = act g (j x)) : SimplePart act U := by
  have := irreducible_of_comparison_surjective ρ Φ hΦ hs
  exact simple_realized_image ρ j hj hr he

/-- Starting with a simple object and a single semisimple realization
with descent for idempotents, extract a unitary singleton from the
isobaric data. Identify both L-functions globally in meromorphic normal
form, for every independent continuation with the unitary local data. -/
theorem conditional_reciprocity
    {act : G → V →ₗ[K] V} {U : Submodule K V} {Y : Type*} [Category* Y] [Preadditive Y]
    [IsIdempotentComplete Y] {X : Y} [Simple X]
    {W : Type*} [AddCommGroup W] [Module K W] [Nontrivial W]
    (ρ : Representation K G W) [ρ.IsSemisimpleRepresentation]
    (real : (X ⟶ X) → IntertwiningMap ρ ρ) (r0 : real 0 = 0) (r1 : real (𝟙 X) = 1)
    (desc : ∀ p : IntertwiningMap ρ ρ, IsIdempotentElem p →
      ∃ q : X ⟶ X, q ≫ q = q ∧ real q = p)
    (e : W →ₗ[K] V) (ein : Function.Injective e) (eim : e.range = U)
    (eact : ∀ g x, e (ρ g x) = act g (e x))
    {n : ℕ} (R : G →* GL (Fin n) K)
    (j : (Fin n → K) →ₗ[K] V) (hj : Function.Injective j) (hr : j.range = U)
    (he : ∀ g x, j ((R g).val *ᵥ x) = act g (j x))
    (rk : C → ℕ) (twist : C → C) (unitary : C → Prop)
    (linv : Multiset C → P → ℂ → ℂ) (arch : Multiset C → ℂ → ℂ)
    (poles : Multiset C → Multiset ℝ) (shifts : Multiset C → Multiset ℂ)
    (A : Multiset C) (w : ℤ)
    (hc : A.card = 1 ↔ (0 < n ∧ ∀ W : Submodule K (Fin n → K),
      (∀ g, ∀ x ∈ W, (R g).val *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤))
    (ht : ∀ π, rk (twist π) = rk π)
    (hrk : (A.map rk).sum = n) (hu : ∀ π ∈ A.map twist, unitary π)
    (D : P → ℂ → ℂ) (gamma : ℂ → ℂ)
    (hfin : D = linv A)
    (hshift : ∀ v z, linv (A.map twist) v z = linv A v (z + w / 2))
    (t : ℕ) (N : ℝ) (η : ℂ) (Λ L : ℂ → ℂ)
    (hpole : Multiset.replicate t 0 = poles (A.map twist))
    (entire : Differentiable ℂ L)
    (hL : ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
      HasProd (fun v => (D v s)⁻¹) (L s / (s - w / 2 - 1) ^ t))
    (hΛ : ∃ μ : Multiset ℂ, (∀ z, (μ.map fun x => Gammaℝ (z + x)).prod = gamma (z + w / 2)) ∧
      Completed (fun v z => D v (z + w / 2)) μ (Multiset.replicate t 0) N η (fun z => Λ (z + w / 2)))
    (harch : ∀ z, ((shifts (A.map twist)).map fun x => (Gammaℝ (z + x))⁻¹).prod =
      arch (A.map twist) z)
    (hunique : ∀ μ, Completed (linv (A.map twist)) μ (Multiset.replicate t 0)
      N η (fun z => Λ (z + w / 2)) → μ = shifts (A.map twist)) :
    ∃ π, A.map twist = {π} ∧ unitary π ∧ rk π = n ∧
      poles {π} = Multiset.replicate t 0 ∧
      (∀ s, (∀ v, D v s = linv {π} v (s - w / 2)) ∧
        (gamma s)⁻¹ = arch {π} (s - w / 2)) ∧
      (∃ g H, UnitaryL (linv {π}) (shifts {π}) N g H) ∧
      ∀ g H, UnitaryL (linv {π}) (shifts {π}) N g H → ExactShift w t L Λ g H := by
  have := irreducible_of_projector_descent ρ real r0 r1 desc
  have hs : SimplePart act U := simple_realized_image ρ e ein eim eact
  obtain ⟨π,hπ,huπ,hrπ,hp,ha,hord,hnum⟩ :=
    reciprocity_of_data hs R j hj hr he rk twist unitary linv arch poles shifts A w hc ht hrk hu
      D gamma hfin hshift t N η Λ L hpole hL hΛ harch hunique
  rw [hp] at hnum
  exact ⟨π,hπ,huπ,hrπ,hp,ha,from_entire_numerators w entire hord hnum⟩

end
end Level23.LineB
