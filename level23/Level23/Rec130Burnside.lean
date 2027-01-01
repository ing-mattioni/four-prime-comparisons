module

public import Level23.Simple129Absolute
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Burnside's theorem and separation by trace for irreducible representations.
No finiteness hypothesis on the group or restriction on the characteristic. -/
@[expose] public section
open scoped MonoidAlgebra
namespace Level23.LineB.Baez

variable {k G V : Type*} [Field k] [IsAlgClosed k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible]

/-- Every linear endomorphism is the action of an element of the group algebra. -/
theorem burnside : Function.Surjective ρ.asAlgebraHom := by
  classical
  intro f
  let B := Module.finBasis k V
  have hs : Realization.scalarEnd ρ :=
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).surjective
  obtain ⟨r, hr⟩ := Realization.dense_action ρ hs f (Finset.univ.image B)
  exact ⟨r, B.ext fun i => (hr _ (Finset.mem_image_of_mem B (Finset.mem_univ i))).symm⟩

/-- Pairing with the operators of the group alone detects any endomorphism.
After spanning, it suffices to test against rank one maps. -/
theorem trace_detects (T : Module.End k V)
    (h : ∀ g : G, LinearMap.trace k V (T * ρ g) = 0) : T = 0 := by
  have ha (y : k[G]) : LinearMap.trace k V (T * ρ.asAlgebraHom y) = 0 := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero,mul_zero,map_zero]
    | add x y hx hy => rw [map_add,mul_add,map_add,hx,hy,zero_add]
    | single g a =>
      rw [Representation.asAlgebraHom_single,mul_smul_comm,map_smul,h g,smul_zero]
  apply LinearMap.ext
  intro v
  apply (Module.forall_dual_apply_eq_zero_iff k (T v)).mp
  intro φ
  obtain ⟨y,hy⟩ := burnside ρ (φ.smulRight v)
  have he : T * ρ.asAlgebraHom y = φ.smulRight (T v) := by
    rw [hy]
    apply LinearMap.ext
    intro w
    rw [Module.End.mul_apply,LinearMap.smulRight_apply,LinearMap.smulRight_apply,map_smul]
  have hz := ha y
  rwa [he,LinearMap.trace_smulRight] at hz

theorem trace_test (x : k[G])
    (h : ∀ g : G, LinearMap.trace k V (ρ.asAlgebraHom x * ρ g) = 0) :
    ρ.asAlgebraHom x = 0 :=
  trace_detects ρ _ h

end Level23.LineB.Baez
