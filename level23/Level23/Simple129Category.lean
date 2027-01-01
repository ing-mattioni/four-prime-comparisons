module

public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-! A fully faithful realization whose essential image is closed under subobjects
preserves simple objects. These arguments use neither a splitting of the subobject
nor semisimplicity of the target. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits

namespace Level23.LineB.Realization
variable {C D : Type*} [Category* C] [Category* D]
  (F : C ⥤ D) [F.Full] [F.Faithful]

/-- Every embedding in the image lifts up to a change of source by an isomorphism.
One needs only that the domain of this particular embedding belong to the image. -/
theorem lift_mono {X : C} {Y : D} (f : Y ⟶ F.obj X) [Mono f] (h : F.essImage Y) :
    ∃ (Z : C) (i : F.obj Z ≅ Y) (g : Z ⟶ X), Mono g ∧ F.map g = i.hom ≫ f := by
  obtain ⟨Z, ⟨i⟩⟩ := h
  refine ⟨Z, i, F.preimage (i.hom ≫ f), F.mono_of_mono_map ?_, F.map_preimage _⟩
  rw [F.map_preimage]
  infer_instance

section
variable [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms]

/-- An objectwise criterion. Only the nonzero subobjects of this image matter. -/
theorem simple_of_lifts (X : C) [Simple X]
    (h : ∀ {Y : D} (f : Y ⟶ F.obj X) [Mono f], f ≠ 0 → F.essImage Y) :
    Simple (F.obj X) := by
  constructor
  intro Y f hf
  constructor
  · intro hi he
    have hu : 𝟙 (F.obj X) = 0 := by
      exact (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) he).trans comp_zero)
    exact id_nonzero X (F.map_eq_zero_iff.mp ((F.map_id X).trans hu))
  intro hn
  obtain ⟨Z, i, g, hg, he⟩ := lift_mono F f (h f hn)
  have hn' : g ≠ 0 := by
    intro hz
    apply hn
    apply (cancel_epi i.hom).mp
    rw [← he, hz, F.map_zero, comp_zero]
  have hi := isIso_of_mono_of_nonzero hn'
  have ei : f = i.inv ≫ F.map g := by rw [he, Iso.inv_hom_id_assoc]
  rw [ei]
  infer_instance

variable [F.essImage.IsClosedUnderSubobjects]

theorem simple_image (X : C) [Simple X] : Simple (F.obj X) :=
  simple_of_lifts F X fun f _ _ => F.essImage.prop_of_mono f (F.obj_mem_essImage X)

theorem simple_iff [F.PreservesMonomorphisms] (X : C) :
    Simple X ↔ Simple (F.obj X) :=
  ⟨fun _ => simple_image F X, fun _ => F.simple_of_simple_obj X⟩

end
end Level23.LineB.Realization
