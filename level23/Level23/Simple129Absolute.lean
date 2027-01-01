module

public import Level23.Simple129Tensor
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! No assumption that the group is finite or the action factors through
a finite quotient. The scalar endomorphism criterion works for modules of
arbitrary dimension. Algebraic closedness is used only in the corollary. -/
@[expose] public section
open scoped MonoidAlgebra TensorProduct
namespace Level23.LineB.Realization
noncomputable section

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (K : Type*) [Field K] [Algebra k K] (ρ : Representation k G V)

theorem rank_one_tensor {I : Type*} (B : Module.Basis I k V) (i : I) (y : V)
    (x : K ⊗[k] V) :
    ((B.coord i).smulRight y).baseChange K x =
      (B.baseChange K).repr x i ⊗ₜ[k] y := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul,LinearMap.smulRight_apply,Module.Basis.coord_apply,
      Module.Basis.baseChange_repr_tmul,TensorProduct.smul_tmul]
  | add x z hx hz => rw [map_add,hx,hz,map_add,Finsupp.add_apply,TensorProduct.add_tmul]

theorem stable_top [ρ.IsIrreducible] (h : scalarEnd ρ)
    (U : Subrepresentation (scalar K ρ)) (hu : U ≠ ⊥) : U = ⊤ := by
  have hn : U.toSubmodule ≠ ⊥ :=
    fun e => hu (Subrepresentation.toSubmodule_injective e)
  obtain ⟨x,hx,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let B := Module.Free.chooseBasis k V
  have hi : ∃ i, (B.baseChange K).repr x i ≠ 0 := by
    by_contra! h0
    exact hz ((B.baseChange K).repr.injective (by ext i; rw [h0,map_zero]; rfl))
  obtain ⟨i,hi⟩ := hi
  have hy (y : V) : (1 : K) ⊗ₜ[k] y ∈ U.toSubmodule := by
    apply (U.toSubmodule.smul_mem_iff hi).mp
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one,← rank_one_tensor]
    exact stable_end K ρ h U _ hx
  apply top_unique
  intro t ht
  clear ht
  change t ∈ U.toSubmodule
  induction t using TensorProduct.inductionOn with
  | tmul a y =>
    simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using
      U.toSubmodule.smul_mem a (hy y)
  | add _ _ h₁ h₂ => exact U.toSubmodule.add_mem h₁ h₂

/-- Jacobson density and a scalar commutant imply absolute irreducibility. -/
theorem absolute_of_scalarEnd [ρ.IsIrreducible] (h : scalarEnd ρ) :
    (scalar K ρ).IsIrreducible := by
  have hn : Nontrivial ρ.asModule := IsSimpleModule.nontrivial k[G] _
  have hv : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  have ne : Nontrivial (K ⊗[k] V) := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    exact ⟨⟨(1 : K) ⊗ₜ[k] x,0,fun eq => hx
      ((Module.FaithfullyFlat.one_tmul_eq_zero_iff k V (A := K) x).mp eq)⟩⟩
  have : Nontrivial (Subrepresentation (scalar K ρ)) :=
    ⟨⟨⊥,⊤,fun e => (bot_ne_top : (⊥ : Submodule K (K ⊗[k] V)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule e)⟩⟩
  exact IsSimpleOrder.of_forall_eq_top (stable_top K ρ h)

theorem absolute [IsAlgClosed k] [FiniteDimensional k V] [ρ.IsIrreducible] :
    (scalar K ρ).IsIrreducible :=
  absolute_of_scalarEnd K ρ
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).surjective

end
end Level23.LineB.Realization
