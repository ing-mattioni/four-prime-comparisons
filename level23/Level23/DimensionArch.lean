module
public import Level23.DimensionReconstruct
public import Level23.UnitaryAction

/-! The vanishing criterion for the two real components, for a matrix
coefficient whose left vector transforms in the weight-one type. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold
namespace Level23.Adelic.Automorphic.Form
open Arch
noncomputable section

variable (B : Form)

private theorem pi_ap (g h : G A) (v : B.H) :
    B.π (g*h) v = B.π g (B.π h v) := by rw [map_mul]; rfl

private theorem paired_action (a c : G ℝ) (b d : G F) :
    join a b * join c d = join (a*c) (b*d) :=
  Units.ext (paired_mul a c b d)

def atReal (L : B.H →L[ℂ] ℂ) (w : G F) (a g : G ℝ) : ℂ :=
  L (B.π (join (a*g) w) B.vector)

theorem atReal_holomorphic (hh : ∀ L : B.H →L[ℂ] ℂ,
    MDiff (fun z : ℍ => L (B.π (point z) B.vector) / (Real.sqrt z.im : ℂ)))
    (L : B.H →L[ℂ] ℂ) (w : G F) (a : G ℝ) :
    MDiff (normalized (B.atReal L w a)) := by
  let L' := L.comp (B.π (join a w)).toContinuousLinearEquiv.toContinuousLinearMap
  have he (z : ℍ) : L' (B.π (point z) B.vector) = B.atReal L w a (z.toSL2R : G ℝ) := by
    change L (B.π (join a w) (B.π (point z) B.vector)) = _
    rw [← pi_ap,point,paired_action,mul_one]
    rfl
  have H := hh L'
  simp_rw [he] at H
  exact H

theorem atReal_right (L : B.H →L[ℂ] ℂ) (w : G F) (a g k : G ℝ)
    (hp : 0 < k.det.val) (hk : k • I = I) :
    B.atReal L w a (g * k) = weight k * B.atReal L w a g := by
  have he : join (a * (g*k)) w = join (a*g) w * join k 1 := by
    rw [paired_action,mul_one,mul_assoc]
  rw [atReal,atReal,he,pi_ap,
    π_vector,weight_one _ hp hk,map_smul,map_smul,map_smul,smul_eq_mul]
  rfl

theorem arch_cancel
    (hh : ∀ L : B.H →L[ℂ] ℂ, MDiff (fun z : ℍ =>
      L (B.π (point z) B.vector) / (Real.sqrt z.im : ℂ)))
    (g : G ℝ) (w : G F) (L : B.H →L[ℂ] ℂ)
    (hk : ∀ k : G ℝ, 0 < k.det.val → k • I = I → ∀ u,
      L (B.π (join k 1) u) = ((Real.sqrt k.det.val : ℂ) / denom k I) * L u)
    (hv : L (B.π (join 1 w) B.vector) = 0) :
    L (B.π (join g w) B.vector) = 0 := by
  rcases g.det.ne_zero.lt_or_gt with hg|hg
  · have hp : 0 < (J*g).det.val := by
      rw [map_mul,det_J,Units.val_mul,Units.val_neg,Units.val_one,neg_one_mul]
      exact neg_pos.mpr hg
    have H := reconstruct_zero _ (B.atReal_holomorphic hh L w J)
      (B.atReal_right L w J) (-Complex.I) (by rw [neg_sq,Complex.I_sq])
    have he (t : ℝ) (x : G ℝ) : B.atReal L w J (rot t * x) =
        (Real.sqrt (rot t).det.val : ℂ) / (1 - t*(-Complex.I)) * B.atReal L w J x := by
      have h : join (J * (rot t*x)) w = join (rot (-t)) 1 * join (J*x) w := by
        rw [paired_action,one_mul,← mul_assoc,refl_rot,mul_assoc]
      rw [atReal,atReal,h,pi_ap,hk _ (rot_pos _) (rot_I _),
        rot_denom,coe_I,rot_det,rot_det,neg_sq,Complex.ofReal_neg,neg_mul,mul_neg]
    have hr := H he (by simp) _ hp
    rwa [atReal,← mul_assoc,← sq,J_sq,one_mul] at hr
  · have he (t : ℝ) (x : G ℝ) : B.atReal L w 1 (rot t * x) =
        (Real.sqrt (rot t).det.val : ℂ) / (1 - t*Complex.I) * B.atReal L w 1 x := by
      have h : join (rot t*x) w = join (rot t) 1 * join x w := by
        rw [paired_action,one_mul]
      rw [atReal,atReal,one_mul,one_mul,h,pi_ap,hk _ (rot_pos _) (rot_I _),
        rot_denom,coe_I]
    have H := reconstruct_zero _ (B.atReal_holomorphic hh L w 1)
      (B.atReal_right L w 1) Complex.I Complex.I_sq he
      (by rw [atReal,one_mul,hv,mul_zero]) g hg
    rwa [atReal,one_mul] at H

end
end Level23.Adelic.Automorphic.Form
