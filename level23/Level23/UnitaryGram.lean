module
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
The Gram presentation of a Hilbert space. Its pre-space is the free vector
space on the symbols i : ι, with scalar product computed solely by K. The
separated completion quotients out all null vectors.
-/
@[expose] public section
open scoped ComplexConjugate
open UniformSpace
namespace Level23.Gram
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def pairing (K : ι → ι → ℂ) (a b : ι →₀ ℂ) : ℂ :=
  a.sum fun i x => b.sum fun j y => conj x * (y * K i j)

theorem pairing_eq {K : ι → ι → ℂ} {f : ι → E} (h : ∀ i j, inner ℂ (f i) (f j) = K i j)
    (a b : ι →₀ ℂ) :
    pairing K a b = inner ℂ (Finsupp.linearCombination ℂ f a) (Finsupp.linearCombination ℂ f b) := by
  simp only [pairing,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,h]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,mul_left_comm]

structure Kernel (ι : Type) where
  K : ι → ι → ℂ
  nonneg : ∀ a, 0 ≤ (pairing K a a).re
  hermitian : ∀ i j, conj (K j i) = K i j

def ofFamily (K : ι → ι → ℂ) (f : ι → E) (h : ∀ i j, inner ℂ (f i) (f j) = K i j) :
    Kernel ι where
  K := K
  nonneg a := by rw [pairing_eq h]; exact inner_self_nonneg (𝕜 := ℂ) (x := Finsupp.linearCombination ℂ f a)
  hermitian i j := by rw [← h,← h,inner_conj_symm]

namespace Kernel
variable (P : Kernel ι)

def Free (_ : Kernel ι) : Type := ι →₀ ℂ

instance : AddCommGroup P.Free := inferInstanceAs (AddCommGroup (ι →₀ ℂ))
instance : Module ℂ P.Free := inferInstanceAs (Module ℂ (ι →₀ ℂ))

def forget : P.Free ≃ₗ[ℂ] (ι →₀ ℂ) := LinearEquiv.refl _ _

instance core : PreInnerProductSpace.Core ℂ P.Free where
  inner a b := pairing P.K (P.forget a) (P.forget b)
  conj_inner_symm a b := by
    unfold pairing
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum,map_mul,starRingEnd_self_apply,P.hermitian]
    simp only [mul_left_comm]
  add_left a b c := by
    simp only [pairing,map_add]
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add,add_mul]
  smul_left a b r := by
    simp only [pairing,map_smul]
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,← mul_assoc]
  re_inner_nonneg a := P.nonneg _

instance : SeminormedAddCommGroup P.Free :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
instance : InnerProductSpace ℂ P.Free := .ofCore _

abbrev Space := Completion P.Free

def generator (i : ι) : P.Space := ↑(P.forget.symm (Finsupp.single i 1))

variable [CompleteSpace E] (f : ι → E) (h : ∀ i j, inner ℂ (f i) (f j) = P.K i j)

def synth (h : ∀ i j, inner ℂ (f i) (f j) = P.K i j) : P.Free →ₗᵢ[ℂ] E where
  toLinearMap := (Finsupp.linearCombination ℂ f).comp P.forget.toLinearMap
  norm_map' a := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    exact congrArg (fun z : ℂ => Real.sqrt z.re)
      (pairing_eq h (P.forget a) (P.forget a)).symm

theorem synth_generator (h : ∀ i j, inner ℂ (f i) (f j) = P.K i j) (i : ι) :
    (P.synth f h).fromCompletion (P.generator i) = f i := by
  rw [generator,LinearIsometry.fromCompletion_apply_coe]
  change Finsupp.linearCombination ℂ f (Finsupp.single i 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

end Kernel
end
end Level23.Gram
