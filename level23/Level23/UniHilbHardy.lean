module
public import Level23.UniHilbArch
public import Level23.UniHilbSimple
public import Level23.HardyCoefficient

/-! The real orbit of the weight-one vector. The coherent vectors
transform by the weight one factor, and reflection interchanges the
two components of the real representation. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Uniform.Form
open Arch
noncomputable section

open Automorphic.Form (realInc)
open Automorphic (infinityCoeff)
variable {D : Datum} (B : Form D)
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
  rw [π_vector,weight_one D _ hp hk,map_smul]
  rfl

theorem pure_rot (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    B.archRep k B.pure = weight k • B.pure := by
  rw [pure,map_smul,rep_rotation _ _ hp hk,smul_comm]

def WeightLine (x : B.H) : Prop :=
  ∀ k : G ℝ, 0 < k.det.val → k • I = I → B.archRep k x = weight k • x

theorem weight_dual {x : B.H} (hx : B.WeightLine x) (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) (y : B.H) :
    ⟪x, B.archRep k y⟫_ℂ = weight k * ⟪x,y⟫_ℂ := by
  have H := (B.archRep k).inner_map_map x y
  have Hw := (B.archRep k).norm_map B.pure
  rw [hx _ hp hk,inner_smul_left] at H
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

theorem wave_holomorphic (hh : B.ArchHolomorphic) (L : B.H →L[ℂ] ℂ) :
    MDiff (fun z : ℍ => L (B.wave z)) := by
  have h := hh ((‖B.vector‖ : ℂ)⁻¹ • L)
  convert h using 1
  funext z
  rw [wave,pure,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rfl

private theorem matrix_identity (hh : B.ArchHolomorphic) (L : B.H →L[ℂ] ℂ)
    (s : ℂ) (hs : s^2 = -1)
    (hl : ∀ (t : ℝ) (u : B.H),
      L (B.archRep (rot t) u) = (Real.sqrt (rot t).det.val : ℂ) / (1 - t*s) * L u)
    (z : ℍ) : ((z : ℂ) + s) * L (B.wave z) = (Complex.I+s) * L B.pure := by
  let E := fun g : G ℝ => L (B.archRep g B.pure)
  have hr (a k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
      E (a*k) = weight k * E a := by
    unfold E
    rw [rep_mul,pure_rot _ _ hp hk,map_smul,map_smul,smul_eq_mul]
  have hL (t : ℝ) (g : G ℝ) : E (rot t*g) =
      (Real.sqrt (rot t).det.val : ℂ) / (1 - t*s) * E g := by
    unfold E
    rw [rep_mul,hl]
  let a := fun z : ℍ => (z : ℂ) + s
  have ha : MDiff a := mdifferentiable_coe.add mdifferentiable_const
  have he : normalized E = fun z : ℍ => L (B.wave z) := by
    funext w
    rw [normalized,wave,map_smul,smul_eq_mul,div_eq_inv_mul]
  have hN : MDiff (normalized E) := he.symm ▸ B.wave_holomorphic hh L
  have H := rotation_constant (ha.mul hN) (reconstruct_rot E hr s hs hL) z
  rw [Pi.mul_apply,Pi.mul_apply,he] at H
  simpa only [a,coe_I,B.wave_I] using H

theorem scalar_wave (hh : B.ArchHolomorphic) {x : B.H} (hx : B.WeightLine x) (z : ℍ) :
    ⟪x,B.wave z⟫_ℂ = 2 * Complex.I / ((z : ℂ) + Complex.I) * ⟪x,B.pure⟫_ℂ := by
  have H := B.matrix_identity hh (innerSL ℂ x) Complex.I Complex.I_sq (by
    intro t u
    rw [innerSL_apply_apply,innerSL_apply_apply,weight_dual _ hx _ (rot_pos _) (rot_I _),
      weight,rot_denom,coe_I]) z
  have h : (z : ℂ) + Complex.I ≠ 0 := by
    intro hz
    have him := congrArg Complex.im hz
    rw [Complex.add_im,Complex.I_im,Complex.zero_im] at him
    change z.im + 1 = 0 at him
    linarith [z.im_pos]
  rw [div_mul_eq_mul_div,eq_div_iff h,mul_comm]
  simpa [innerSL_apply_apply,two_mul] using H

theorem scalar_reflected (hh : B.ArchHolomorphic) {x : B.H} (hx : B.WeightLine x) (z : ℍ) :
    ⟪x,B.archRep J (B.wave z)⟫_ℂ = 0 := by
  let L := (innerSL ℂ x).comp
    (B.archRep J).toContinuousLinearEquiv.toContinuousLinearMap
  have he (v : B.H) : L v = ⟪x,B.archRep J v⟫_ℂ := rfl
  have H := B.matrix_identity hh L (-Complex.I) (by rw [neg_sq,Complex.I_sq]) (by
    intro t u
    rw [he,he,← rep_mul,refl_rot,rep_mul,weight_dual _ hx _ (rot_pos _) (rot_I _),
      weight,rot_denom,coe_I,rot_det,rot_det,neg_sq,Complex.ofReal_neg,neg_mul,mul_neg])
  let a := fun z : ℍ => (z : ℂ) + -Complex.I
  have ha : MDiff a := mdifferentiable_coe.add mdifferentiable_const
  have hz : a * (fun w : ℍ => L (B.wave w)) = 0 := by
    funext w
    exact (H w).trans (by rw [add_neg_cancel,zero_mul]; rfl)
  have hn : a ≠ 0 := by
    intro h
    have H := congrFun h (⟨2 * Complex.I, by norm_num⟩ : ℍ)
    change 2 * Complex.I + -Complex.I = 0 at H
    exact Complex.I_ne_zero (by linear_combination H)
  exact congrFun (((UpperHalfPlane.mul_eq_zero_iff ha (B.wave_holomorphic hh L)).mp hz).resolve_left hn) z

theorem eigen_coefficient (hh : B.ArchHolomorphic) {x : B.H} (hx : B.WeightLine x) (g : G ℝ) :
    ⟪x,B.archRep g B.pure⟫_ℂ = infinityCoeff g * ⟪x,B.pure⟫_ℂ := by
  rw [infinityCoeff]
  rcases g.det.ne_zero.lt_or_gt with hg|hg
  · have hp : 0 < (J*g).det.val := by
      rw [map_mul,det_J,Units.val_mul,Units.val_neg,Units.val_one,neg_one_mul]
      exact neg_pos.mpr hg
    have H := congrArg (B.archRep J) (B.wave_raw (J*g) hp)
    rw [← rep_mul,← mul_assoc,← sq,J_sq,one_mul,map_smul] at H
    rw [H,inner_smul_right,scalar_reflected _ hh hx,mul_zero,ite_eq_right (not_lt.mpr hg.le),zero_mul]
  · rw [wave_raw _ _ hg,inner_smul_right,scalar_wave _ hh hx,ite_eq_left hg,mul_assoc]


theorem real_coefficient (hh : B.ArchHolomorphic) (g : G ℝ) :
    ⟪B.pure,B.archRep g B.pure⟫_ℂ = infinityCoeff g := by
  rw [B.eigen_coefficient hh B.pure_rot,inner_self_eq_norm_sq_to_K,B.norm_pure]
  simp

/-- The positive extremal type inside the real cyclic component is simple,
by holomorphy and the rotation identity alone. -/
theorem weight_line (hh : B.ArchHolomorphic) (x : B.H)
    (hm : x ∈ B.subspace realInc) (hx : B.WeightLine x) :
    ∃ c : ℂ, x = c • B.pure := by
  let c := ⟪B.pure,x⟫_ℂ
  let L := innerSL ℂ (x - c • B.pure)
  have he (g : G ℝ) : B.π (realInc g) B.pure ∈ L.ker := by
    change ⟪x - c • B.pure,B.archRep g B.pure⟫_ℂ = 0
    rw [inner_sub_left,inner_smul_left,B.eigen_coefficient hh hx,B.real_coefficient hh,
      show conj c = ⟪x,B.pure⟫_ℂ from inner_conj_symm _ _,mul_comm,sub_self]
  have hv := (B.subspace realInc).sub_mem hm ((B.subspace realInc).smul_mem c (B.pure_mem realInc))
  have hz : ⟪x-c • B.pure,x-c • B.pure⟫_ℂ = 0 :=
    B.sub_minimal realInc L.ker L.isClosed_ker he hv
  exact ⟨c,sub_eq_zero.mp (inner_self_eq_zero.mp hz)⟩

theorem arch_simple (hh : B.ArchHolomorphic) (W : Submodule ℂ (B.subspace realInc))
    (hc : IsClosed (W : Set (B.subspace realInc)))
    (hw : ∀ g, ∀ x ∈ W, B.subaction realInc g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  refine B.sub_simple realInc ?_ W hc hw
  intro T ht
  have hx : B.WeightLine (T (B.unit realInc)).val := by
    intro k hp hk
    have hu : B.subaction realInc k (B.unit realInc) = weight k • B.unit realInc :=
      Subtype.ext (B.pure_rot k hp hk)
    have he := ht k (B.unit realInc)
    rw [hu,map_smul] at he
    exact congrArg Subtype.val he.symm
  obtain ⟨c,he⟩ := B.weight_line hh _ (T (B.unit realInc)).property hx
  exact ⟨c,Subtype.ext he⟩

end
end Level23.Adelic.Uniform.Form

namespace Level23.Adelic.Uniform
open Automorphic.Form (realInc Hardy Sz)
open Automorphic (infinityAction real_matrix_coefficient)
noncomputable section

theorem hardy_total (W : Submodule ℂ Hardy) (hc : IsClosed (W : Set Hardy))
    (hw : ∀ g, infinityAction g (Sz (false,I)) ∈ W) : W = ⊤ := by
  apply top_unique
  rw [← RKHS.kerFun_dense Hardy]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨x,u,rfl⟩
  obtain ⟨g,c,h⟩ := Automorphic.petersson.sample_in_orbit x
  have he : Sz x = c • infinityAction g (Sz (false,I)) := by
    apply Automorphic.hardyEmbedding.injective
    rw [map_smul,Automorphic.hardyEmbedding_intertwines,Automorphic.hardyEmbedding_pure,
      Automorphic.hardyEmbedding_sample]
    exact h
  have hs : RKHS.kerFun Hardy x u = u • Sz x := by rw [Sz,← map_smul,smul_eq_mul,mul_one]
  rw [hs,he]
  exact W.smul_mem _ (W.smul_mem _ (hw g))

/-- All members of the family have the same archimedean place. The
intertwiner is uniquely specified by the positive weight-one unit vector. -/
theorem real_match (D : Datum) :
    ∃! U : Hardy ≃ₗᵢ[ℂ] (petersson D).subspace realInc,
      U (Sz (false,I)) = (petersson D).unit realInc ∧
        ∀ g x, U (infinityAction g x) = (petersson D).subaction realInc g (U x) :=
  (petersson D).sub_equivalence realInc infinityAction _ hardy_total
    (fun g => (real_matrix_coefficient g).trans
      ((petersson D).real_coefficient (weak_holomorphic D) g).symm)

theorem real_irreducible (D : Datum) (W : Submodule ℂ ((petersson D).subspace realInc))
    (hc : IsClosed (W : Set ((petersson D).subspace realInc)))
    (hw : ∀ g, ∀ x ∈ W, (petersson D).subaction realInc g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  exact (petersson D).arch_simple (weak_holomorphic D) W hc hw

theorem real_continuous (D : Datum) :
    Continuous (fun p : G ℝ × (petersson D).subspace realInc =>
      (petersson D).subaction realInc p.1 p.2) :=
  (petersson D).subaction_continuous realInc (join_cont.comp
    (continuous_id.prodMk continuous_const))

end
end Level23.Adelic.Uniform
