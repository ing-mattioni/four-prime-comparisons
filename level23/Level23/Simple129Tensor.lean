module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Scalar extension of monoid representations. An individual tensor tests
only finitely many vectors. Jacobson density then replaces each endomorphism
on that tensor by an element of the monoid algebra. -/
@[expose] public section
open scoped MonoidAlgebra TensorProduct
namespace Level23.LineB.Realization
noncomputable section

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (K : Type*) [Field K] [Algebra k K] (ρ : Representation k G V)

def scalar : Representation K G (K ⊗[k] V) :=
  (Module.End.baseChangeHom k K V).toMonoidHom.comp ρ

theorem scalar_apply (g : G) (x : K ⊗[k] V) :
    scalar K ρ g x = (ρ g).baseChange K x := rfl

theorem scalar_tmul (g : G) (a : K) (v : V) :
    scalar K ρ g (a ⊗ₜ[k] v) = a ⊗ₜ[k] ρ g v := by
  rw [scalar_apply,LinearMap.baseChange_tmul]

theorem finite_test (x : K ⊗[k] V) :
    ∃ s : Finset V, ∀ f g : Module.End k V, (∀ v ∈ s, f v = g v) →
      f.baseChange K x = g.baseChange K x := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    refine ⟨{v},fun f g h => ?_⟩
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,h v (Finset.mem_singleton_self _)]
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t,fun f g h => ?_⟩
    rw [map_add,map_add,hs f g (fun v hv => h v (Finset.mem_union_left _ hv)),
      ht f g (fun v hv => h v (Finset.mem_union_right _ hv))]

/-- Scalar commutant over the ground field. -/
def scalarEnd : Prop := Function.Surjective (algebraMap k (Module.End k[G] ρ.asModule))

theorem dense_action [ρ.IsIrreducible] (h : scalarEnd ρ)
    (f : Module.End k V) (s : Finset V) :
    ∃ r : k[G], ∀ v ∈ s, f v = ρ.asAlgebraHom r v := by
  classical
  let L : Module.End (Module.End k[G] ρ.asModule) ρ.asModule :=
    { toFun := fun x => ρ.asModuleEquiv.symm (f (ρ.asModuleEquiv x))
      map_add' := by intro x y; simp
      map_smul' := by
        intro a x
        obtain ⟨c,rfl⟩ := h a
        change ρ.asModuleEquiv.symm (f (ρ.asModuleEquiv (c • x))) =
          c • ρ.asModuleEquiv.symm (f (ρ.asModuleEquiv x))
        rw [map_smul,map_smul,map_smul] }
  obtain ⟨r, hr⟩ := jacobson_density L (s.image ρ.asModuleEquiv.symm)
  exact ⟨r,fun v hv => congrArg ρ.asModuleEquiv
    (hr _ (Finset.mem_image_of_mem ρ.asModuleEquiv.symm hv))⟩

theorem stable_algebra (U : Subrepresentation (scalar K ρ)) (r : k[G])
    {x : K ⊗[k] V} (hx : x ∈ U) :
    (ρ.asAlgebraHom r).baseChange K x ∈ U := by
  induction r using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero,LinearMap.baseChange_zero,LinearMap.zero_apply]
    exact U.toSubmodule.zero_mem
  | add a b ha hb =>
    rw [map_add,LinearMap.baseChange_add,LinearMap.add_apply]
    exact U.toSubmodule.add_mem ha hb
  | single g a =>
    rw [Representation.asAlgebraHom_single,LinearMap.baseChange_smul,LinearMap.smul_apply]
    exact U.toSubmodule.smul_of_tower_mem a (U.apply_mem_toSubmodule g hx)

theorem stable_end [ρ.IsIrreducible] (h : scalarEnd ρ)
    (U : Subrepresentation (scalar K ρ)) (f : Module.End k V)
    {x : K ⊗[k] V} (hx : x ∈ U) : f.baseChange K x ∈ U := by
  obtain ⟨s,hs⟩ := finite_test K x
  obtain ⟨r,hr⟩ := dense_action ρ h f s
  rw [hs f _ hr]
  exact stable_algebra K ρ U r hx

end
end Level23.LineB.Realization
