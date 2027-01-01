module
public import Level23.SplMatch
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Scalar extension of an arbitrary representation and its concrete
comparison with the span of coefficientwise images on finite sets. -/
@[expose] public section
open scoped Classical TensorProduct
namespace Level23.Artin.CubicFamily.Split.ArtinExtension
noncomputable section
open ArtinMotive Representation

variable {k G V W X : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (K : Type) [Field K] [Algebra k K]

def extend (ρ : Representation k G V) : Representation K G (K ⊗[k] V) :=
  (Module.End.baseChangeHom k K V).toMonoidHom.comp ρ

theorem extend_tmul (ρ : Representation k G V) (g : G) (a : K) (x : V) :
    extend K ρ g (a ⊗ₜ[k] x) = a ⊗ₜ[k] ρ g x := rfl

def extendEquiv {ρ : Representation k G V} {τ : Representation k G W} (e : ρ.Equiv τ) :
    (extend K ρ).Equiv (extend K τ) := by
  refine .mk (LinearEquiv.baseChange k K V W e.toLinearEquiv) (fun g => ?_)
  have h := congrArg (LinearMap.baseChange K) (e.isIntertwining' g)
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at h
  exact h

variable {σ : G →* Equiv.Perm X} (U : Subrepresentation (hZero k σ))

def evaluate : IntertwiningMap (extend K U.toRepresentation) (hZero K σ) where
  toLinearMap := (TensorProduct.piScalarRightHom k K K X).comp
    (U.toSubmodule.subtype.baseChange K)
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add,h,h']
    | tmul a f =>
      simp only [LinearMap.comp_apply,extend_tmul,LinearMap.baseChange_tmul,
        TensorProduct.piScalarRightHom_tmul]
      rfl

theorem evaluate_tmul (a : K) (f : U.toSubmodule) :
    evaluate K U (a ⊗ₜ[k] f) = a • (algebraMap k K ∘ f.val) := by
  change TensorProduct.piScalarRightHom k K K X (a ⊗ₜ[k] f.val) = _
  rw [TensorProduct.piScalarRightHom_tmul]
  ext i
  simp [Algebra.smul_def,mul_comm]

theorem evaluate_injective [Fintype X] : Function.Injective (evaluate K U) :=
  (TensorProduct.piScalarRight k K K X).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := K) U.toSubmodule.subtype
      U.toSubmodule.injective_subtype)

theorem evaluate_range : (evaluate K U).range = changeCoeffs U (algebraMap k K) := by
  apply Subrepresentation.toSubmodule_injective
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change evaluate K U x ∈ (changeCoeffs U (algebraMap k K)).toSubmodule
    induction x using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | tmul a f =>
      rw [evaluate_tmul]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨f,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact ⟨1 ⊗ₜ[k] f, (evaluate_tmul K U 1 f).trans (one_smul _ _)⟩

def scalarEquiv [Fintype X] : (extend K U.toRepresentation).Equiv
    (changeCoeffs U (algebraMap k K)).toRepresentation := by
  rw [← evaluate_range]
  let T := evaluate K U
  exact .mk (LinearEquiv.ofInjective T.toLinearMap (evaluate_injective K U)) fun g =>
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (T.isIntertwining' g) x)

end
end Level23.Artin.CubicFamily.Split.ArtinExtension
