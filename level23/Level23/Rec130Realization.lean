module
public import Level23.Rec130Selection
public import Level23.Simple129Rep
public import Level23.Span128Realization

/-! Conditional reciprocity for a simple object, with all geometric and
automorphic hypotheses visible. The final specialization proves the density
input for finite quotient times torus. This module imports no OpenAI theorems. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits Module Level23.Reciprocity Level23.Artin
namespace Level23.LineB.Baez
noncomputable section
open Rank127
universe u

variable {k G H ι : Type*} [Field k] [Group G] [Group H]
    {C : Type*} [Category* C] [HasZeroMorphisms C]
    {A : Catalogue} {w : ℤ} {B : Factors} {r : ℕ}

section general
variable (F : C ⥤ Rep.{u} k G) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    [F.essImage.IsClosedUnderSubobjects] (X : C) [Simple X]

theorem from_realization (m : Match A (F.obj X).ρ w B r) :
    r = 1 ∧ ∃! π, π ∈ Set.range m.labels ∧ Answer A w (finrank k (F.obj X)) B π :=
  extract m (Realization.irreducible F X)

/-- Passage from a simple object through a realization and restriction
to a dense subgroup. No semisimplicity assumption on the target. -/
theorem from_dense {q : H →* G} {x : G → ι → k}
    (hd : Density.Dense q x) (hreg : Density.Regular x (F.obj X).ρ)
    (m : Match A ((F.obj X).ρ.comp q) w B r) :
    r = 1 ∧ ∃! π, π ∈ Set.range m.labels ∧ Answer A w (finrank k (F.obj X)) B π :=
  extract m ((Density.irreducible_iff hd hreg).mpr (Realization.irreducible F X))

end general

variable {Γ : Type*} [Group Γ] [Finite Γ] [CharZero k]
    (F : C ⥤ Rep.{u} k (Γ × kˣ)) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    [F.essImage.IsClosedUnderSubobjects] (X : C) [Simple X]
    (q : Absolute →* Γ) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)

theorem at_one_prime (hq : Function.Surjective q)
    (hreg : Density.Regular Density.coordinates (F.obj X).ρ)
    (m : Match A ((F.obj X).ρ.comp (Density.joint q ℓ i)) w B r) :
    r = 1 ∧ ∃! π, π ∈ Set.range m.labels ∧ Answer A w (finrank k (F.obj X)) B π :=
  from_dense F X (Density.cyclo_dense q ℓ i hq) hreg m

/-- The categorical conclusion and reconstruction of the unique integral
power are unconditional on the automorphic side. -/
theorem reconstruct [Nontrivial (F.obj X)] (hq : Function.Surjective q)
    (hreg : Density.Regular Density.coordinates (F.obj X).ρ) :
    ∃! t : ℤ × Representation k Γ (F.obj X), t.2.IsIrreducible ∧
      (F.obj X).ρ.comp (Density.joint q ℓ i) =
        (Density.weight t.2 t.1).comp (Density.joint q ℓ i) :=
  Density.classify_restriction q ℓ i hq hreg
    ((Density.irreducible_iff (Density.cyclo_dense q ℓ i hq) hreg).mpr
      (Realization.irreducible F X))

end
end Level23.LineB.Baez
