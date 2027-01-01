module

public import Level23.Simple129Spaces
public import Level23.Span128Subquotients
public import Mathlib.RepresentationTheory.Rep.Res

/-! The subobject criterion applied to the full category of representations
regular for the given affine coordinates, after restriction along a dense map. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe w
namespace Level23.LineB.Realization
noncomputable section

/-- Under closure by subobjects, no separate exactness hypothesis is needed
for preservation of monomorphisms when the target is preadditive with kernels. -/
theorem preserves_mono {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [Preadditive D] [HasKernels D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    [F.essImage.IsClosedUnderSubobjects] : F.PreservesMonomorphisms := by
  constructor
  intro X Y f hf
  apply Preadditive.mono_of_kernel_zero
  obtain ⟨Z, i, g, _, hg⟩ := lift_mono F (kernel.ι (F.map f))
    (F.essImage.prop_of_mono (kernel.ι (F.map f)) (F.obj_mem_essImage X))
  have hz : g = 0 := by
    apply (cancel_mono f).mp
    apply F.map_injective
    rw [zero_comp,F.map_zero,F.map_comp,hg,Category.assoc,kernel.condition,comp_zero]
  apply (cancel_epi i.hom).mp
  rw [← hg,hz,F.map_zero,comp_zero]

theorem realization_iff {C k G : Type*} [Category* C] [HasZeroMorphisms C]
    [Field k] [Monoid G] (F : C ⥤ Rep.{w} k G)
    [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    [F.essImage.IsClosedUnderSubobjects] (X : C) :
    Simple X ↔ (F.obj X).ρ.IsIrreducible := by
  have := preserves_mono F
  exact simple_iff_irreducible F X

open Density
variable {k G H I : Type*} [Field k] [Group G] [Group H]
    (q : H →* G) (x : G → I → k)

def polynomialRep : ObjectProperty (Rep.{w} k G) := fun A => Regular x A.ρ

abbrev restriction : (polynomialRep.{w} x).FullSubcategory ⥤ Rep.{w} k H :=
  (polynomialRep x).ι ⋙ Rep.resFunctor q

theorem full_restriction (hd : Dense q x) : (restriction.{w} q x).Full := by
  constructor
  intro A B f
  let e := restrictHom hd (ρ := A.obj.ρ) (σ := B.obj.ρ) A.property B.property
  obtain ⟨g,hg⟩ := e.surjective f.hom
  exact ⟨(polynomialRep x).homMk (Rep.ofHom g), Rep.hom_ext hg⟩

theorem closed_restriction (hd : Dense q x) :
    (restriction.{w} q x).essImage.IsClosedUnderSubobjects := by
  constructor
  rintro Y Z f hf ⟨A, ⟨i⟩⟩
  let t := f ≫ i.inv
  let U : Subrepresentation (A.obj.ρ.comp q) := t.hom.range
  have ha : Regular x A.obj.ρ := A.property
  let W := lattice hd ha U
  have e : Y.ρ.Equiv U.toRepresentation :=
    Representation.Equiv.mk (LinearEquiv.ofInjective t.hom.toLinearMap
      ((Rep.mono_iff_injective t).mp inferInstance)) (by
        intro h
        apply LinearMap.ext
        intro y
        exact Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ t.hom h y))
  exact ⟨⟨Rep.of W.toRepresentation,ha.part W⟩,⟨(Rep.mkIso e).symm⟩⟩

theorem regular_simple (hd : Dense q x) (A : (polynomialRep.{w} x).FullSubcategory) :
    Simple A ↔ Representation.IsIrreducible (A.obj.ρ.comp q) := by
  have := full_restriction.{w} q x hd
  have := closed_restriction.{w} q x hd
  exact realization_iff (restriction q x) A

/-- All stable subspaces after restriction lift uniquely, including individual
copies of isomorphic constituents and nonsplit subrepresentations. -/
theorem regular_lift (hd : Dense q x) (A : (polynomialRep.{w} x).FullSubcategory)
    (U : Subrepresentation (A.obj.ρ.comp q)) :
    ∃! S : Subobject A, LinearMap.range S.arrow.hom.hom.toLinearMap = U.toSubmodule := by
  have := full_restriction.{w} q x hd
  have := closed_restriction.{w} q x hd
  have := preserves_mono (restriction.{w} q x)
  exact unique_subobject (restriction q x) A U

end
end Level23.LineB.Realization
