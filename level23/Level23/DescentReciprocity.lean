module
public import Level23.DescentCriterion
public import Level23.HZeroConditional

/-! Conditional reciprocity using small-field projector classes and a nil
kernel. The automorphic and analytic premises remain exactly those of
conditional_reciprocity. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits Representation Matrix Complex
namespace Level23.LineB.Descent
noncomputable section

variable {K V G C P : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

/-- Cycle representatives need only exist over the smaller algebraically
closed field. No idempotence is required of these representatives.
The descent hypothesis at the realization place is now a conclusion. -/
theorem reciprocity_from_cycles
    {act : G → V →ₗ[K] V} {U : Submodule K V} {Y : Type*} [Category* Y] [Preadditive Y]
    [IsIdempotentComplete Y] {X : Y} [Simple X]
    {W : Type*} [AddCommGroup W] [Module K W] [Nontrivial W]
    (ρ : Representation K G W) [ρ.IsSemisimpleRepresentation]
    (real : (X ⟶ X) → IntertwiningMap ρ ρ) (r0 : real 0 = 0) (r1 : real (𝟙 X) = 1)
    {k d H : Type*} [Field k] [IsAlgClosed k] [Algebra k K] [Fintype d] [DecidableEq d]
    (M : H → Matrix d d k) (T : End X →+* Matrix d d k)
    (E : Module.End K W ≃ₐ[K] Matrix d d K)
    (hn : NilKernel T) (hcycle : CycleClasses M T) (hm : ModelsCommutant M ρ E)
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
  exact conditional_reciprocity ρ real r0 r1
    (projector_descent M T ρ E hn hcycle trivial_of_simple hm real r0 r1)
    e ein eim eact R j hj hr he rk twist unitary linv arch poles shifts A w hc ht hrk hu
    D gamma hfin hshift t N η Λ L hpole entire hL hΛ harch hunique

end
end Level23.LineB.Descent
