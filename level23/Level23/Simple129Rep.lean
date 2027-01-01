module

public import Level23.Simple129Category
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Rep.Iso

/-! Specialization to actual linear representations. The category of representations
here has arbitrary dimension, arbitrary characteristic and arbitrary monoid. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra
universe w

namespace Level23.LineB.Realization
variable {k G : Type*} [Field k] [Monoid G]

theorem simple_rep_iff (A : Rep.{w} k G) : Simple A ↔ A.ρ.IsIrreducible := by
  rw [← simple_obj_iff Rep.toModuleMonoidAlgebra A,
    Representation.irreducible_iff_isSimpleModule_asModule]
  exact simple_iff_isSimpleModule (R := k[G]) (M := A.ρ.asModule)

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  (F : C ⥤ Rep.{w} k G) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
  [F.essImage.IsClosedUnderSubobjects] (X : C)

theorem irreducible [Simple X] : (F.obj X).ρ.IsIrreducible :=
  (simple_rep_iff _).mp (simple_image F X)

theorem irreducible_iso [Simple X] {V : Type w} [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (e : Rep.of ρ ≅ F.obj X) : ρ.IsIrreducible :=
  (simple_rep_iff _).mp ((Simple.iff_of_iso e).mpr (simple_image F X))

theorem simple_iff_irreducible [F.PreservesMonomorphisms] :
    Simple X ↔ (F.obj X).ρ.IsIrreducible :=
  (simple_iff F X).trans (simple_rep_iff _)

end Level23.LineB.Realization
