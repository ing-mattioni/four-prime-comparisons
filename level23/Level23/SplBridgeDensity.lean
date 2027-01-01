module
public import Mathlib

/-! Burnside's criterion over an algebraically closed field, without a
finiteness requirement on the group. The trace pairing is nondegenerate
in every characteristic. -/
@[expose] public section
open Module Representation
open scoped MonoidAlgebra
namespace Level23.LineB.Character
noncomputable section

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]

theorem trace_nondegenerate (T : End k V) (h : ∀ S : End k V, LinearMap.trace k V (T * S) = 0) :
    T = 0 := by
  apply LinearMap.ext
  intro v
  apply (Module.finBasis k V).repr.injective
  ext i
  let f := (Module.finBasis k V).coord i
  have he : T * f.smulRight v = f.smulRight (T v) := by
    exact LinearMap.ext fun _ => T.map_smul _ _
  have hx := h (f.smulRight v)
  rw [he,LinearMap.trace_smulRight] at hx
  rw [LinearMap.zero_apply,map_zero]
  exact hx

variable (ρ : Representation k G V)

theorem density [IsAlgClosed k] [ρ.IsIrreducible] : Function.Surjective ρ.asAlgebraHom := by
  classical
  intro T
  let e := ρ.asModuleEquiv
  let U := e.symm.conj T
  let F : End (End k[G] ρ.asModule) ρ.asModule :=
    { toFun := U
      map_add' := U.map_add
      map_smul' := by
        intro c x
        obtain ⟨a,rfl⟩ :=
          (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).surjective c
        change U (a • x) = a • U x
        exact U.map_smul _ _ }
  let b := Module.finBasis k V
  obtain ⟨x,hx⟩ := jacobson_density F (Finset.univ.image fun i => e.symm (b i))
  refine ⟨x,b.ext fun i => ?_⟩
  have he := congrArg e (hx (e.symm (b i)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  change e (e.symm (T (e (e.symm (b i))))) = ρ.asModuleEquiv (x • e.symm (b i)) at he
  rw [asModuleEquiv_map_smul] at he
  change e (e.symm (T (e (e.symm (b i))))) = ρ.asAlgebraHom x (e (e.symm (b i))) at he
  simpa only [LinearEquiv.apply_symm_apply] using he.symm

end
end Level23.LineB.Character
