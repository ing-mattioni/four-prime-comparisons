module

public import Level23.Simple129Lattice
public import Level23.Simple129Rep
public import Mathlib.Algebra.Category.ModuleCat.Subobject

/-! A concrete lattice correspondence, with a formula for the subspace
belonging to every monomorphism and an irreducibility test on its image. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra
universe w

namespace Level23.LineB.Realization
noncomputable section

theorem module_range {R : Type*} [Ring R] {M N : ModuleCat.{w} R} (f : M ⟶ N) [Mono f] :
    ModuleCat.subobjectModule N (Subobject.mk f) = LinearMap.range f.hom := by
  let i := Subobject.underlyingIso f
  change LinearMap.range (Subobject.mk f).arrow.hom = _
  apply le_antisymm
  · have eq : i.hom ≫ f = (Subobject.mk f).arrow := Subobject.underlyingIso_hom_comp_eq_mk _
    rw [← eq,ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  · have eq : i.inv ≫ (Subobject.mk f).arrow = f := Subobject.underlyingIso_arrow _
    conv_lhs => rw [← eq,ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _

variable {k G : Type*} [Field k] [Monoid G]

local instance module_closed :
    (Rep.toModuleMonoidAlgebra.{w} (k := k) (G := G)).essImage.IsClosedUnderSubobjects where
  prop_of_mono _ _ _ := Functor.EssSurj.mem_essImage _ _

def repSpaces (A : Rep.{w} k G) : Subobject A ≃o Subrepresentation A.ρ :=
  (imageOrderIso Rep.toModuleMonoidAlgebra A).trans <|
    (ModuleCat.subobjectModule (ModuleCat.of k[G] A.ρ.asModule)).trans
      (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := A.ρ)).symm

theorem repSpaces_mk {A B : Rep.{w} k G} (f : B ⟶ A) [Mono f] :
    (repSpaces A (Subobject.mk f)).toSubmodule = LinearMap.range f.hom.toLinearMap := by
  change (Subrepresentation.ofSubmodule' (ρ := A.ρ)
    (ModuleCat.subobjectModule (Rep.toModuleMonoidAlgebra.obj A)
      (imageOrderIso Rep.toModuleMonoidAlgebra A (Subobject.mk f)))).toSubmodule = _
  rw [imageOrderIso_mk, module_range]
  rfl

theorem irreducible_subrep {A : Rep.{w} k G} (U : Subrepresentation A.ρ) :
    U.toRepresentation.IsIrreducible ↔ IsAtom U := by
  let i : Rep.of U.toRepresentation ⟶ A := Rep.ofHom ⟨U.toSubmodule.subtype, fun _ => rfl⟩
  have hi : Mono i := (Rep.mono_iff_injective i).mpr U.toSubmodule.subtype_injective
  have hu : repSpaces A (Subobject.mk i) = U := by
    apply Subrepresentation.toSubmodule_injective
    rw [repSpaces_mk]
    exact Submodule.range_subtype _
  exact (simple_rep_iff (Rep.of U.toRepresentation)).symm.trans <|
    (Simple.iff_of_iso (Subobject.underlyingIso i).symm).trans <|
    (subobject_simple_iff_isAtom _).trans <|
    ((repSpaces A).isAtom_iff _).symm.trans (congrArg IsAtom hu).to_iff

variable {C : Type*} [Category* C] (F : C ⥤ Rep.{w} k G)
  [F.PreservesMonomorphisms] [F.Full] [F.Faithful] [F.essImage.IsClosedUnderSubobjects]

def spaces (X : C) : Subobject X ≃o Subrepresentation (F.obj X).ρ :=
  (imageOrderIso F X).trans (repSpaces (F.obj X))

theorem spaces_mk {X Y : C} (i : Y ⟶ X) [Mono i] :
    (spaces F X (Subobject.mk i)).toSubmodule = LinearMap.range (F.map i).hom.toLinearMap := by
  rw [spaces, OrderIso.trans_apply, imageOrderIso_mk, repSpaces_mk]

theorem unique_subobject (X : C) (U : Subrepresentation (F.obj X).ρ) :
    ∃! S : Subobject X, LinearMap.range (F.map S.arrow).hom.toLinearMap = U.toSubmodule := by
  have key (S : Subobject X) :
      LinearMap.range (F.map S.arrow).hom.toLinearMap = U.toSubmodule ↔ spaces F X S = U := by
    rw [← spaces_mk, Subobject.mk_arrow, Subrepresentation.toSubmodule_injective.eq_iff]
  obtain ⟨S,hS⟩ := (spaces F X).surjective U
  exact ⟨S,(key S).mpr hS, fun T hT => (spaces F X).injective (((key T).mp hT).trans hS.symm)⟩

theorem simple_iff_irreducible_space [HasZeroMorphisms C] [HasZeroObject C]
    {X : C} (S : Subobject X) :
    Simple (S : C) ↔ (spaces F X S).toRepresentation.IsIrreducible := by
  rw [irreducible_subrep, OrderIso.isAtom_iff, subobject_simple_iff_isAtom]

theorem unique_simple [HasZeroMorphisms C] [HasZeroObject C] (X : C)
    (U : Subrepresentation (F.obj X).ρ) (hs : U.toRepresentation.IsIrreducible) :
    ∃! S : Subobject X, Simple (S : C) ∧
      LinearMap.range (F.map S.arrow).hom.toLinearMap = U.toSubmodule := by
  obtain ⟨S, h, hu⟩ := unique_subobject F X U
  refine ⟨S,⟨?_,h⟩,fun T hT => hu T hT.2⟩
  rw [← spaces_mk, Subobject.mk_arrow, Subrepresentation.toSubmodule_injective.eq_iff] at h
  rw [simple_iff_irreducible_space F, h]
  exact hs

end
end Level23.LineB.Realization
