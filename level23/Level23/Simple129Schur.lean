module

public import Level23.Simple129Descent

/-! A one-place test for absolute irreducibility. The testing field is
algebraically closed and the fields to which the conclusion transfers are
arbitrary extensions of the original coefficient field. -/
@[expose] public section
open scoped MonoidAlgebra TensorProduct
open Representation
namespace Level23.LineB.Realization
noncomputable section

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (K : Type*) [Field K] [Algebra k K] (ρ : Representation k G V)

def scalarIntertwiner (f : IntertwiningMap ρ ρ) :
    IntertwiningMap (scalar K ρ) (scalar K ρ) where
  toLinearMap := f.toLinearMap.baseChange K
  isIntertwining' g := by
    change (f.toLinearMap.baseChange K).comp ((ρ g).baseChange K) =
      ((ρ g).baseChange K).comp (f.toLinearMap.baseChange K)
    rw [← LinearMap.baseChange_comp,← LinearMap.baseChange_comp,f.2 g]

theorem scalar_descends [Nontrivial V] (f : Module.End k V) (b : K)
    (h : ∀ x : K ⊗[k] V, f.baseChange K x = b • x) :
    ∃ c : k, ∀ v, f v = c • v := by
  classical
  let B := Module.Free.chooseBasis k V
  obtain ⟨i⟩ := B.index_nonempty
  have he := congrArg (fun x => (B.baseChange K).repr x i) (h (1 ⊗ₜ[k] B i))
  rw [LinearMap.baseChange_tmul,TensorProduct.smul_tmul',smul_eq_mul,mul_one,
    Module.Basis.baseChange_repr_tmul,Module.Basis.baseChange_repr_tmul,B.repr_self_apply,
    ite_eq_left rfl,one_smul] at he
  refine ⟨B.repr (f (B i)) i,fun v => ?_⟩
  apply sub_eq_zero.mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff k V (A := K) _).mp
  rw [TensorProduct.tmul_sub,← LinearMap.baseChange_tmul,h,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one,← TensorProduct.smul_tmul,he,sub_self]

theorem scalarEnd_of_closed [FiniteDimensional k V] [IsAlgClosed K]
    [(scalar K ρ).IsIrreducible] : scalarEnd ρ := by
  have hi := scalar_reflects K ρ
  have hn : Nontrivial ρ.asModule := IsSimpleModule.nontrivial k[G] _
  have hv : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  intro t
  obtain ⟨f,rfl⟩ := (IntertwiningMap.equivAlgEnd ρ).surjective t
  obtain ⟨b,hb⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := scalar K ρ)).surjective (scalarIntertwiner K ρ f)
  have he (x : K ⊗[k] V) : f.toLinearMap.baseChange K x = b • x := by
    rw [IntertwiningMap.algebraMap_apply] at hb
    exact congrArg (fun g : IntertwiningMap (scalar K ρ) (scalar K ρ) => g x) hb.symm
  obtain ⟨c,hc⟩ := scalar_descends K f.toLinearMap b he
  refine ⟨c,?_⟩
  rw [← (IntertwiningMap.equivAlgEnd ρ).commutes c, IntertwiningMap.algebraMap_apply]
  exact congrArg (IntertwiningMap.equivAlgEnd ρ)
    (IntertwiningMap.ext (LinearMap.ext fun v => (hc v).symm))

theorem closed_test [FiniteDimensional k V] [IsAlgClosed K] :
    (scalar K ρ).IsIrreducible ↔ ρ.IsIrreducible ∧ scalarEnd ρ :=
  ⟨fun _ => ⟨scalar_reflects K ρ,scalarEnd_of_closed K ρ⟩,
    fun ⟨_,h⟩ => absolute_of_scalarEnd K ρ h⟩

theorem transfer (L : Type*) [Field L] [Algebra k L] [FiniteDimensional k V]
    [IsAlgClosed K] [(scalar K ρ).IsIrreducible] : (scalar L ρ).IsIrreducible := by
  have := scalar_reflects K ρ
  exact absolute_of_scalarEnd L ρ (scalarEnd_of_closed K ρ)

end
end Level23.LineB.Realization
