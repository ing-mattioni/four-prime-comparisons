module
public import Level23.DimensionArch

/-! The real orbit of the weight-one vector. The coherent vectors
transform by the weight one factor, and reflection interchanges the
two components of the real representation. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic.Form
open Arch
noncomputable section

def realInc : G ℝ →* G A where
  toFun g := join g 1
  map_one' := Units.ext paired_one
  map_mul' g h := by
    apply Units.ext
    change paired (g*h) 1 = paired g 1 * paired h 1
    rw [paired_mul,one_mul]

variable (B : Form)
abbrev archRep := B.π.comp realInc

def ArchHolomorphic : Prop :=
  ∀ L : B.H →L[ℂ] ℂ, MDiff (fun z : ℍ =>
    L (B.π (point z) B.vector) / (Real.sqrt z.im : ℂ))

theorem rep_mul (g h : G ℝ) (v : B.H) :
    B.archRep (g*h) v = B.archRep g (B.archRep h v) := by
  rw [map_mul]; rfl

theorem rep_one (v : B.H) : B.archRep 1 v = v := by
  rw [map_one]; rfl

theorem rep_rotation (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    B.archRep k B.vector = weight k • B.vector := by
  change B.π (join k 1) B.vector = _
  rw [π_vector,weight_one _ hp hk,map_smul]
  rfl

def pure : B.H := (‖B.vector‖ : ℂ)⁻¹ • B.vector

theorem norm_pure : ‖B.pure‖ = 1 := by
  rw [pure,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr B.vector_ne_zero)]

theorem pure_rot (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    B.archRep k B.pure = weight k • B.pure := by
  rw [pure,map_smul,rep_rotation _ _ hp hk,smul_comm]

theorem pure_dual (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) (y : B.H) :
    ⟪B.pure, B.archRep k y⟫_ℂ = weight k * ⟪B.pure,y⟫_ℂ := by
  have H := (B.archRep k).inner_map_map B.pure y
  have Hw := (B.archRep k).norm_map B.pure
  rw [pure_rot _ _ hp hk,inner_smul_left] at H
  rw [pure_rot _ _ hp hk,norm_smul,B.norm_pure,mul_one] at Hw
  rw [← H,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Hw]
  norm_num

def wave (z : ℍ) : B.H :=
  (Real.sqrt z.im : ℂ)⁻¹ • B.archRep (z.toSL2R : G ℝ) B.pure

theorem wave_I : B.wave I = B.pure := by
  have h : (I.toSL2R : G ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp [wave,h]

theorem wave_raw (g : G ℝ) (hg : 0 < g.det.val) :
    B.archRep g B.pure = weight g • B.wave (g • I) := by
  apply ext_inner_left ℂ
  intro u
  let E := fun g : G ℝ => ⟪u, B.archRep g B.pure⟫_ℂ
  have hr (a k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
      E (a*k) = weight k * E a := by
    unfold E
    rw [rep_mul,pure_rot _ _ hp hk,map_smul,inner_smul_right]
  rw [wave,inner_smul_right,inner_smul_right,mul_comm (Real.sqrt _ : ℂ)⁻¹,← div_eq_mul_inv]
  exact reconstruct E hr g hg

theorem wave_covariant (g : G ℝ) (hg : 0 < g.det.val) (z : ℍ) :
    B.archRep g (B.wave z) =
      ((Real.sqrt g.det.val : ℂ) / denom g z) • B.wave (g • z) := by
  let a := (z.toSL2R : G ℝ)
  have hz : a • I = z := z.toSL2R_smul_I
  have hd : a.det = 1 := Matrix.SpecialLinearGroup.coeToGL_det _
  have hp : 0 < a.det.val := by rw [hd]; exact one_pos
  have he : weight (g*a) = ((Real.sqrt g.det.val : ℂ) / denom g z) * weight a := by
    rw [weight,weight,map_mul,Units.val_mul,Real.sqrt_mul hg.le,Complex.ofReal_mul,
      denom_cocycle_σ,σ,ite_eq_left hp,ContinuousAlgEquiv.refl_apply,hz,div_mul_div_comm]
  change B.archRep g ((Real.sqrt z.im : ℂ)⁻¹ • B.archRep a B.pure) = _
  rw [map_smul,← rep_mul,wave_raw _ _ (by rwa [map_mul,hd,mul_one]),he,mul_smul g a,
    hz,smul_smul,show weight a = _ from weight_z z,mul_comm _ (Real.sqrt z.im : ℂ),
    ← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne'),one_mul]

theorem wave_holomorphic (hh : B.ArchHolomorphic) (L : B.H →L[ℂ] ℂ) :
    MDiff (fun z : ℍ => L (B.wave z)) := by
  have h := hh ((‖B.vector‖ : ℂ)⁻¹ • L)
  convert h using 1
  funext z
  rw [wave,pure,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rfl

end
end Level23.Adelic.Automorphic.Form
