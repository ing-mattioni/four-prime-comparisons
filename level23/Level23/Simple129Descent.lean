module

public import Level23.Simple129Absolute
public import Level23.Simple129Rep

/-! Reflection of irreducibility by scalar extension without assuming algebraic
closedness, and a realization criterion after extending the coefficient field. -/
@[expose] public section
open scoped MonoidAlgebra TensorProduct
open CategoryTheory CategoryTheory.Limits
namespace Level23.LineB.Realization
noncomputable section

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (K : Type*) [Field K] [Algebra k K] (ρ : Representation k G V)

def extendSub (U : Subrepresentation ρ) : Subrepresentation (scalar K ρ) where
  toSubmodule := U.toSubmodule.baseChange K
  apply_mem_toSubmodule := by
    intro g x hx
    obtain ⟨z,hz⟩ := Submodule.toBaseChange_surjective' _ _ hx
    rw [← hz]
    clear hx hz x
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      rw [Submodule.coe_toBaseChange_tmul,scalar_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem a (U.apply_mem_toSubmodule g v.property)
    | add z t hz ht => rw [map_add,Submodule.coe_add,map_add]; exact Submodule.add_mem _ hz ht

def extendEmbedding : Subrepresentation ρ ↪o Subrepresentation (scalar K ρ) where
  toFun := extendSub K ρ
  inj' _ _ h := Subrepresentation.toSubmodule_injective <| Submodule.baseChange_injective
    (congrArg Subrepresentation.toSubmodule h)
  map_rel_iff' := Submodule.baseChange_le_iff

theorem scalar_reflects [(scalar K ρ).IsIrreducible] : ρ.IsIrreducible := by
  have hn : Nontrivial (scalar K ρ).asModule := IsSimpleModule.nontrivial K[G] _
  have hn' : Nontrivial (K ⊗[k] V) := (scalar K ρ).asModuleEquiv.injective.nontrivial
  have hv : Nontrivial V := by
    by_contra! h
    obtain ⟨x,hx⟩ := exists_ne (0 : K ⊗[k] V)
    apply hx
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul a v => rw [Subsingleton.elim v 0,TensorProduct.tmul_zero]
    | add x y he hf => rw [he,hf,add_zero]
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⟨⊥,⊤,fun e => (bot_ne_top : (⊥ : Submodule k V) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule e)⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro U hu
  have hi := (extendEmbedding K ρ).injective
  rcases eq_bot_or_eq_top (extendEmbedding K ρ U) with h|h
  · exfalso
    apply hu
    apply hi
    rw [h]
    exact (Subrepresentation.toSubmodule_injective (Submodule.baseChange_bot K)).symm
  · apply hi
    rw [h]
    exact (Subrepresentation.toSubmodule_injective (Submodule.baseChange_top K)).symm

theorem scalar_iff [FiniteDimensional k V] [IsAlgClosed k] :
    (scalar K ρ).IsIrreducible ↔ ρ.IsIrreducible :=
  ⟨fun _ => scalar_reflects K ρ, fun _ => absolute K ρ⟩

universe w
variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  (F : C ⥤ Rep.{w} k G) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
  [F.essImage.IsClosedUnderSubobjects] (X : C)
  [FiniteDimensional k (F.obj X)] [IsAlgClosed k]

theorem absolute_image [Simple X] : (scalar K (F.obj X).ρ).IsIrreducible :=
  (scalar_iff K _).mpr (irreducible F X)

theorem simple_iff_scalar [F.PreservesMonomorphisms] :
    Simple X ↔ (scalar K (F.obj X).ρ).IsIrreducible :=
  (simple_iff_irreducible F X).trans (scalar_iff K _).symm

end
end Level23.LineB.Realization
