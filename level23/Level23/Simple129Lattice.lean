module

public import Level23.Simple129Category

/-! Recovering the entire partially ordered set of subobjects. In particular,
closure of the essential image under subobjects is equivalent to surjectivity
on subobjects for a fully faithful functor preserving monomorphisms. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits

namespace Level23.LineB.Realization
noncomputable section
variable {C D : Type*} [Category* C] [Category* D]
  (F : C ⥤ D) [F.PreservesMonomorphisms] {X : C}

def imageSub (P : Subobject X) : Subobject (F.obj X) := Subobject.mk (F.map P.arrow)

theorem imageSub_mk {Y : C} (i : Y ⟶ X) [Mono i] :
    imageSub F (Subobject.mk i) = Subobject.mk (F.map i) :=
  Subobject.mk_eq_mk_of_comm _ _ (F.mapIso (Subobject.underlyingIso i)) (by
    simp [← F.map_comp])

variable [F.Full] [F.Faithful]

theorem imageSub_le_iff (P Q : Subobject X) :
    imageSub F P ≤ imageSub F Q ↔ P ≤ Q := by
  constructor
  · intro h
    let i := Subobject.ofMkLEMk (F.map P.arrow) (F.map Q.arrow) h
    apply Subobject.le_of_comm (F.preimage i)
    apply F.map_injective
    rw [F.map_comp,F.map_preimage]
    exact Subobject.ofMkLEMk_comp h
  · intro h
    apply Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE _ _ h))
    rw [← F.map_comp,Subobject.ofLE_arrow]

/-- The order embedding records exactly the subobjects that descend. -/
def imageEmbedding (X : C) : Subobject X ↪o Subobject (F.obj X) where
  toFun := imageSub F
  inj' P Q h := le_antisymm ((imageSub_le_iff F P Q).mp h.le)
    ((imageSub_le_iff F Q P).mp h.ge)
  map_rel_iff' := imageSub_le_iff F _ _

theorem subobject_descends_iff (S : Subobject (F.obj X)) :
    (∃ P : Subobject X, imageSub F P = S) ↔ F.essImage (S : D) := by
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨(P : C), ⟨(Subobject.underlyingIso (F.map P.arrow)).symm⟩⟩
  intro h
  obtain ⟨Z,i,g,hg,he⟩ := lift_mono F S.arrow h
  refine ⟨Subobject.mk g,?_⟩
  rw [imageSub_mk]
  exact Subobject.mk_eq_of_comm _ i he.symm

theorem closure_iff :
    F.essImage.IsClosedUnderSubobjects ↔ ∀ X, Function.Surjective (imageEmbedding F X) := by
  constructor
  · intro h X S
    exact (subobject_descends_iff F S).mpr (h.prop_of_mono S.arrow (F.obj_mem_essImage X))
  intro h
  constructor
  rintro Y Z f _ ⟨X, ⟨i⟩⟩
  let t := f ≫ i.inv
  exact Functor.essImage.ofIso (Subobject.underlyingIso t)
    ((subobject_descends_iff F (Subobject.mk t)).mp (h X _))

/-- The correspondence includes nonsplit subobjects and respects inclusion. -/
def imageOrderIso [F.essImage.IsClosedUnderSubobjects] (X : C) :
    Subobject X ≃o Subobject (F.obj X) :=
  OrderIso.ofSurjective (imageEmbedding F X) ((closure_iff F).mp inferInstance X)

theorem imageOrderIso_mk [F.essImage.IsClosedUnderSubobjects] {Y : C} (i : Y ⟶ X) [Mono i] :
    imageOrderIso F X (Subobject.mk i) = Subobject.mk (F.map i) :=
  imageSub_mk _ _

end
end Level23.LineB.Realization
