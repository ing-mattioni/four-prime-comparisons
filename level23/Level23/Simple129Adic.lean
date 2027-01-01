module

public import Level23.Simple129Schur
public import Level23.CellArtTwist
public import Level23.CellTwistSimple

/-! A one-prime irreducibility test and transfer for the twists of a fixed
representation defined over one coefficient field. This does not identify
realizations which are not known to come from the same representation. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits Level23.Artin
open scoped TensorProduct
namespace Level23.LineB.Realization
noncomputable section

open Tate
universe w
variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (q : Absolute →* G)
    (ℓ : ℕ) [Fact ℓ.Prime] (i : k →+* AlgebraicClosure ℚ_[ℓ]) (j : ℕ)

/-- Scalar extension via the given embedding followed by pullback and the
j-th cyclotomic twist in the arithmetic Frobenius convention. -/
def adic :
    letI := i.toAlgebra
    Representation (AlgebraicClosure ℚ_[ℓ]) Absolute (AlgebraicClosure ℚ_[ℓ] ⊗[k] V) :=
  letI := i.toAlgebra
  twist (scalar (AlgebraicClosure ℚ_[ℓ]) ρ) q (power ℓ j (padicMap ℓ))

theorem adic_criterion [FiniteDimensional k V] (hq : Function.Surjective q) :
    letI := i.toAlgebra
    (adic ρ q ℓ i j).IsIrreducible ↔ ρ.IsIrreducible ∧ scalarEnd ρ := by
  let := i.toAlgebra
  exact (twist_irreducible_iff _ _ _ hq).trans (closed_test (AlgebraicClosure ℚ_[ℓ]) ρ)

theorem one_prime [FiniteDimensional k V] (hq : Function.Surjective q)
    (p : ℕ) [Fact p.Prime] (e : k →+* AlgebraicClosure ℚ_[p]) (r : ℕ) :
    (letI := i.toAlgebra; (adic ρ q ℓ i j).IsIrreducible) ↔
      (letI := e.toAlgebra; (adic ρ q p e r).IsIrreducible) :=
  (adic_criterion ρ q ℓ i j hq).trans (adic_criterion ρ q p e r hq).symm

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
    (F : C ⥤ Rep.{w} k G) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    [F.essImage.IsClosedUnderSubobjects] (X : C)
    [FiniteDimensional k (F.obj X)] [IsAlgClosed k]

theorem adic_realization [Simple X] (hq : Function.Surjective q) :
    letI := i.toAlgebra
    (adic (F.obj X).ρ q ℓ i j).IsIrreducible := by
  let := i.toAlgebra
  exact (twist_irreducible_iff _ _ _ hq).mpr (absolute_image (AlgebraicClosure ℚ_[ℓ]) F X)

theorem adic_equivalence [F.PreservesMonomorphisms] (hq : Function.Surjective q) :
    letI := i.toAlgebra
    Simple X ↔ (adic (F.obj X).ρ q ℓ i j).IsIrreducible := by
  let := i.toAlgebra
  exact (simple_iff_scalar (AlgebraicClosure ℚ_[ℓ]) F X).trans
    (twist_irreducible_iff _ _ _ hq).symm

end
end Level23.LineB.Realization
