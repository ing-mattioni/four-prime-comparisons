module
public import Level23.HardyAction

/-! Explicit formulas for all group elements (positive determinant and
the reflection J, which generates the other component). -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic.Form
open Arch
noncomputable section

variable [Fact szegoMatrix.PosSemidef]
abbrev Hardy := RKHS.OfKernel szegoMatrix
def Sz (x : Domain) := RKHS.kerFun Hardy x 1

theorem Sz_apply (x y : Domain) : Sz y x = szego x y := by
  rw [Sz,RKHS.kerFun_apply,RKHS.OfKernel.kernel_ofKernel]
  change szego x y * 1 = _
  rw [mul_one]

theorem Sz_inner (x : Domain) (f : Hardy) : ⟪Sz x,f⟫_ℂ = f x := by
  rw [Sz,RKHS.kerFun_inner,RCLike.inner_apply,map_one,mul_one]

variable (B : Form) (hh : B.ArchHolomorphic)

theorem action_Sz (g : G ℝ) (x y : Domain) (c : ℂ)
    (he : B.archRep g (B.sample x) = c • B.sample y) :
    B.onHardy hh g (Sz x) = c • Sz y := by
  rw [Sz,Sz,← B.equivalence_sample hh,← B.equivalence_sample hh,
    ← B.intertwining hh,← map_smul]
  exact congrArg (B.equivalence hh) (Subtype.ext he)

theorem action_Sz_left (g : G ℝ) (hp : 0 < g.det.val) (z : ℍ) :
    B.onHardy hh g (Sz (false,z)) =
      ((Real.sqrt g.det.val : ℂ) / denom g (↑(J • z : ℍ))) • Sz (false,(J*g*J) • z) :=
  B.action_Sz hh _ _ _ _ (B.sample_positive g hp z)

theorem action_Sz_right (g : G ℝ) (hp : 0 < g.det.val) (z : ℍ) :
    B.onHardy hh g (Sz (true,z)) =
      ((Real.sqrt (J*g*J).det.val : ℂ) / denom (J*g*J) (↑(J • z : ℍ))) • Sz (true,g • z) :=
  B.action_Sz hh _ _ _ _ (B.sample_negative g hp z)

theorem action_Sz_J (b : Bool) (z : ℍ) :
    B.onHardy hh J (Sz (b,z)) = Sz (!b,z) := by
  rw [Sz,Sz,← B.equivalence_sample hh,← B.equivalence_sample hh,← B.intertwining hh]
  exact congrArg (B.equivalence hh) (Subtype.ext (B.sample_J b z))

theorem action_covariance (g : G ℝ) (x y : Domain) (c : ℂ)
    (he : B.onHardy hh g (Sz x) = c • Sz y) (f : Hardy) :
    conj c * (B.onHardy hh g f) y = f x := by
  have H := (B.onHardy hh g).inner_map_map (Sz x) f
  rwa [he,inner_smul_left,Sz_inner,Sz_inner] at H

theorem action_left (g : G ℝ) (hp : 0 < g.det.val) (z : ℍ) (f : Hardy) :
    conj ((Real.sqrt g.det.val : ℂ) / denom g (↑(J • z : ℍ))) *
      B.onHardy hh g f (false,(J*g*J) • z) = f (false,z) :=
  B.action_covariance hh _ _ _ _ (B.action_Sz_left hh g hp z) f

theorem action_right (g : G ℝ) (hp : 0 < g.det.val) (z : ℍ) (f : Hardy) :
    conj ((Real.sqrt (J*g*J).det.val : ℂ) / denom (J*g*J) (↑(J • z : ℍ))) *
      B.onHardy hh g f (true,g • z) = f (true,z) :=
  B.action_covariance hh _ _ _ _ (B.action_Sz_right hh g hp z) f

theorem action_J (b : Bool) (z : ℍ) (f : Hardy) :
    B.onHardy hh J f (b,z) = f (!b,z) := by
  have h := (B.onHardy hh J).inner_map_map (Sz (!b,z)) f
  rwa [B.action_Sz_J hh,Bool.not_not,Sz_inner,Sz_inner] at h

end
end Level23.Adelic.Automorphic.Form
