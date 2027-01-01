module
public import Level23.HardyKernel

/-! The two coherent systems are orthogonal; the change of real component
is implemented by J. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic.Form
open Arch
noncomputable section

variable (B : Form)

theorem conjugate_positive (a : G ℝ) (ha : 0 < a.det.val) :
    0 < (J*a*J).det.val := by
  rw [map_mul,map_mul,det_J,neg_mul,one_mul,mul_neg_one,neg_neg]
  exact ha

theorem wave_orthogonal (hh : B.ArchHolomorphic) (z w : ℍ) :
    ⟪B.wave z,B.archRep J (B.wave w)⟫_ℂ = 0 := by
  let a := (z.toSL2R : G ℝ)⁻¹
  have ha : a.det = 1 := by rw [show a = (z.toSL2R : G ℝ)⁻¹ from rfl,map_inv,Matrix.SpecialLinearGroup.coeToGL_det,inv_one]
  have hp := conjugate_positive a (by rw [ha]; exact one_pos)
  have he : B.archRep a (B.wave z) = (Real.sqrt z.im : ℂ)⁻¹ • B.pure := by
    rw [wave,map_smul,← rep_mul,show a * (z.toSL2R : G ℝ) = 1 from inv_mul_cancel _,rep_one]
  have hl : a * J = J * (J*a*J) := by
    rw [← mul_assoc,← mul_assoc,← sq,J_sq,one_mul]
  have H := (B.archRep a).inner_map_map (B.wave z) (B.archRep J (B.wave w))
  rw [he,inner_smul_left,← rep_mul,hl,rep_mul _ J (J*a*J),
      wave_covariant _ _ hp,map_smul,inner_smul_right,scalar_reflected _ hh,mul_zero,mul_zero] at H
  exact H.symm

def sample (x : Bool × ℍ) : B.H :=
  if x.1 then B.archRep J (B.wave (J • x.2)) else B.wave (J • x.2)

def szego (x y : Bool × ℍ) : ℂ :=
  if x.1 = y.1 then 2 * Complex.I / ((x.2 : ℂ) - conj (y.2 : ℂ)) else 0

theorem sample0 (z : ℍ) : B.sample (false,z) = B.wave (J • z) := by
  simp only [sample,Bool.false_eq_true,ite_false]

theorem sample1 (z : ℍ) : B.sample (true,z) = B.archRep J (B.wave (J • z)) := by
  simp only [sample,ite_true]

theorem sample_inner (hh : B.ArchHolomorphic) (x y : Bool × ℍ) :
    ⟪B.sample x,B.sample y⟫_ℂ = szego x y := by
  rcases x with ⟨_|_,x⟩ <;> rcases y with ⟨_|_,y⟩
  · rw [sample0,sample0,wave_gram _ hh]
    simp [szego,coe_J_smul,sub_eq_neg_add,add_comm]
  · rw [sample0,sample1,wave_orthogonal _ hh]
    rfl
  · rw [sample1,sample0,inner_eq_zero_symm.mp (B.wave_orthogonal hh (J • y) (J • x))]
    rfl
  · rw [sample1,sample1,LinearIsometryEquiv.inner_map_map,wave_gram _ hh]
    simp [szego,coe_J_smul,sub_eq_neg_add,add_comm]

theorem sample_J (b : Bool) (z : ℍ) :
    B.archRep J (B.sample (b,z)) = B.sample (!b,z) := by
  cases b
  · rw [sample0]
    exact (B.sample1 z).symm
  · rw [sample1,← rep_mul,← sq,J_sq,rep_one]
    exact (B.sample0 z).symm

theorem sample_positive (g : G ℝ) (hp : 0 < g.det.val) (z : ℍ) :
    B.archRep g (B.sample (false,z)) =
      ((Real.sqrt g.det.val : ℂ) / denom g (↑(J • z : ℍ))) •
        B.sample (false,(J*g*J) • z) := by
  simp only [sample,Bool.false_eq_true,ite_false]
  rw [wave_covariant _ _ hp,← mul_smul J,← mul_assoc,← mul_assoc,← sq,J_sq,
    one_mul,mul_smul]

theorem sample_negative (g : G ℝ) (hp : 0 < g.det.val) (z : ℍ) :
    B.archRep g (B.sample (true,z)) =
      ((Real.sqrt (J*g*J).det.val : ℂ) / denom (J*g*J) (↑(J • z : ℍ))) •
        B.sample (true,g • z) := by
  rw [← show B.archRep J (B.sample (false,z)) = B.sample (true,z) from B.sample_J _ _,
    ← rep_mul,show g * J = J * (J*g*J) by
      rw [← mul_assoc,← mul_assoc,← sq,J_sq,one_mul],rep_mul,
    sample_positive _ _ (conjugate_positive _ hp),map_smul,sample_J]
  rw [← mul_assoc,← mul_assoc,← sq,J_sq,one_mul,mul_assoc g J J,← sq,J_sq,mul_one]
  rfl

end
end Level23.Adelic.Automorphic.Form
