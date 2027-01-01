module
public import Level23.HardyCoherent
public import Mathlib.Analysis.InnerProductSpace.Reproducing

/-! The canonical Hilbert realization as two independent copies of the
Szegő space for the upper half-plane. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic.Form
open Arch
noncomputable section

abbrev Domain := Bool × ℍ
def szegoMatrix : Matrix Domain Domain (ℂ →L[ℂ] ℂ) :=
  Matrix.of (fun x y => szego x y • ContinuousLinearMap.id ℂ ℂ)

variable (B : Form)
def realCyclic : Submodule ℂ B.H := (Submodule.span ℂ (Set.range B.sample)).topologicalClosure

theorem realCyclic_closed : IsClosed (B.realCyclic : Set B.H) :=
  Submodule.isClosed_topologicalClosure _

instance : CompleteSpace B.realCyclic :=
  B.realCyclic_closed.completeSpace_coe

theorem sample_mem (x : Domain) : B.sample x ∈ B.realCyclic :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self x))

def evaluation : B.realCyclic →L[ℂ] Domain → ℂ :=
  ContinuousLinearMap.pi fun x =>
    (innerSL ℂ (B.sample x)).comp B.realCyclic.subtypeL

theorem eval_apply (x : Domain) (v : B.realCyclic) :
    B.evaluation v x = ⟪B.sample x,v.val⟫_ℂ := rfl

theorem eval_injective : Function.Injective B.evaluation := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let L := innerSL ℂ v.val
  have H : B.realCyclic ≤ L.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
    rintro _ ⟨x,rfl⟩
    exact inner_eq_zero_symm.mp (show ⟪B.sample x,v.val⟫_ℂ = 0 from congrFun hv x)
  exact Subtype.ext (inner_self_eq_zero.mp (show ⟪v.val,v.val⟫_ℂ = 0 from H v.property))

instance concreteRKHS : RKHS ℂ B.realCyclic Domain ℂ where
  coeCLM := B.evaluation
  coeCLM_injective := B.eval_injective

theorem kernel_vector (x : Domain) (u : ℂ) :
    RKHS.kerFun B.realCyclic x u = u • (⟨B.sample x,B.sample_mem x⟩ : B.realCyclic) := by
  apply ext_inner_right ℂ
  intro v
  rw [RKHS.kerFun_inner]
  change ⟪u,B.evaluation v x⟫_ℂ = ⟪u • B.sample x,v.val⟫_ℂ
  rw [inner_smul_left,RCLike.inner_apply,eval_apply,mul_comm]

theorem kernel_identity (hh : B.ArchHolomorphic) :
    RKHS.kernel B.realCyclic = szegoMatrix := by
  apply Matrix.ext
  intro x y
  apply ContinuousLinearMap.ext
  intro u
  rw [← RKHS.kerFun_apply,B.kernel_vector]
  change ⟪B.sample x,u • B.sample y⟫_ℂ = szego x y * u
  rw [inner_smul_right,B.sample_inner hh,mul_comm]

theorem szego_positive (hh : B.ArchHolomorphic) : szegoMatrix.PosSemidef := by
  rw [← B.kernel_identity hh]
  exact RKHS.posSemidef_kernel _

def equivalence (hh : B.ArchHolomorphic) [Fact szegoMatrix.PosSemidef] :
    B.realCyclic ≃ₗᵢ[ℂ] RKHS.OfKernel szegoMatrix :=
  RKHS.equiv ((B.kernel_identity hh).trans (RKHS.OfKernel.kernel_ofKernel (K := szegoMatrix)).symm)

theorem equivalence_sample (hh : B.ArchHolomorphic) [Fact szegoMatrix.PosSemidef]
    (x : Domain) : B.equivalence hh ⟨B.sample x,B.sample_mem x⟩ =
      RKHS.kerFun (RKHS.OfKernel szegoMatrix) x 1 := by
  have H := RKHS.equiv_kerFun ((B.kernel_identity hh).trans (RKHS.OfKernel.kernel_ofKernel (K := szegoMatrix)).symm) x 1
  rwa [kernel_vector,one_smul] at H

end
end Level23.Adelic.Automorphic.Form
