module
public import Level23.UniHilbPetersson
public import Level23.SiegelHolomorphic
public import Level23.DimensionArch

/-! Holomorphic dependence of every translate along the real section. -/
@[expose] public section
open UpperHalfPlane OMA.P_mo_398280_R1_H4
open scoped MatrixGroups ModularForm Manifold
namespace Level23.Adelic.Uniform
noncomputable section
variable (D : Datum)

theorem point_translate (x : G A) {q : G ℚ} (hq : LevelN.Good D.N x q) (z : ℍ) :
    LevelN.lift D.form (x * point z) / (Real.sqrt z.im : ℂ) =
    (Real.sqrt (qReal q * arch x).det.val : ℂ) * D.form ((qReal q * arch x) • z) /
      denom (qReal q * arch x) z := by
  let g := qReal q * arch x
  let k := (z.toSL2R : G ℝ)
  have he : k.det = 1 := Matrix.SpecialLinearGroup.coeToGL_det _
  have hs : k • I = z := z.toSL2R_smul_I
  have hd : denom k I = 1 / Real.sqrt z.im := by simp [k,denom]
  have hp : LevelN.Good D.N (x * point z) q := by
    refine ⟨by simpa only [point,map_mul,finite_join,mul_one] using hq.1,?_⟩
    rw [point,map_mul arch,arch_join,← mul_assoc,map_mul,he,mul_one]
    exact hq.2
  rw [LevelN.lift_eq D.form hp,point,map_mul arch,arch_join,← mul_assoc,LevelN.realValue,map_mul,he,mul_one,
    mul_smul,hs,denom_cocycle_σ,σ,ite_eq_left (show 0 < k.det.val by simp [he]),ContinuousAlgEquiv.refl_apply,hd,hs]
  have hn : (Real.sqrt z.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne'
  have := denom_ne_zero g z
  field_simp

theorem point_holomorphic (x : G A) :
    MDiff (fun z : ℍ => LevelN.lift D.form (x * point z) / (Real.sqrt z.im : ℂ)) := by
  obtain ⟨q,hq⟩ := LevelN.decomposition D.N x
  simp_rw [point_translate D x hq,div_eq_mul_inv,← zpow_neg_one]
  have hf : MDiff D.form := D.form.holo'
  exact .mul (.mul mdifferentiable_const (hf.comp (mdifferentiable_smul hq.2)))
    (mdifferentiable_denom_zpow _ _)


end
end Level23.Adelic.Uniform

open MeasureTheory UpperHalfPlane Filter Topology
open scoped MatrixGroups Manifold ComplexConjugate
namespace Level23.Adelic.Uniform.Form
noncomputable section

variable {D : Datum} (B : Form D) (μ : Measure (G A)) [IsFiniteMeasure μ]
    (hμ : ∀ f h : space D, B.B f h = ∫ x, conj (f.val x) * h.val x ∂μ)
    (hhol : ∀ x : G A, MDiff (fun z : ℍ => D.lift (x * point z) / (Real.sqrt z.im : ℂ)))

include hμ hhol in
theorem holo_dense (f : space D) :
    MDiff (fun z : ℍ => inner ℂ (B.embed f) (B.π (point z) B.vector) / (Real.sqrt z.im : ℂ)) := by
  let V (z : ℍ) (x : G A) := conj (f.val x) * (D.lift (x * point z) / (Real.sqrt z.im : ℂ))
  have he (z : ℍ) : inner ℂ (B.embed f) (B.π (point z) B.vector) / (Real.sqrt z.im : ℂ) =
      ∫ x, V z x ∂μ := by
    rw [π_vector,inner_embed,hμ,← integral_div]
    simp only [V,translate,mul_div_assoc]
    rfl
  simp_rw [he]
  obtain ⟨C,hC⟩ := bound D f
  obtain ⟨D₀,hD⟩ := D.props.bounded
  have hn (z : ℍ) : Real.sqrt z.im ≠ 0 := (Real.sqrt_pos.mpr z.im_pos).ne'
  refine Siegel.integral_holo μ V ?_ ?_ (fun z => C * (D₀ / Real.sqrt z.im)) ?_ ?_
  · intro z
    exact ((continuous_star.comp (Uniform.continuous D f)).mul
      ((D.props.continuous.comp (continuous_id.mul continuous_const)).div_const _)).aestronglyMeasurable
  · intro x
    exact mdifferentiable_const.mul (hhol x)
  · exact continuous_const.mul (continuous_const.div continuous_im.sqrt hn)
  · intro z x
    simp only [V,norm_mul,Complex.norm_conj,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (hC _) (div_le_div_of_nonneg_right (hD _) (Real.sqrt_nonneg _))
      (by positivity) (le_trans (norm_nonneg _) (hC x))

theorem section_cont : Continuous point :=
  join_cont.comp ((Matrix.SpecialLinearGroup.continuous_toGL.comp
    UpperHalfPlane.continuous_toSL2R).prodMk continuous_const)

theorem holo_pass (v : B.H) :
    TendstoLocallyUniformlyOn
      (fun u (z : ℂ) => inner ℂ u (B.π (point (ofComplex z)) B.vector) /
        (Real.sqrt (ofComplex z).im : ℂ))
      (fun z => inner ℂ v (B.π (point (ofComplex z)) B.vector) /
        (Real.sqrt (ofComplex z).im : ℂ))
      (𝓝[Set.range B.embed] v) {z | 0 < z.im} := by
  apply isOpen_upperHalfPlaneSet.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  let l := (𝓝[Set.range B.embed] v) ×ˢ 𝓝 z
  have ht : Tendsto (fun p : B.H × ℂ => ofComplex p.2) l (𝓝 (ofComplex z)) :=
    (mdifferentiableAt_ofComplex hz).continuousAt.tendsto.comp tendsto_snd
  have hV := (((B.strong B.vector).comp section_cont).tendsto _).comp ht
  have hs := ((Complex.continuous_ofReal.comp continuous_im.sqrt).tendsto _).comp ht
  have hn : (Real.sqrt (ofComplex z).im : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (ofComplex z).im_pos).ne'
  have hu : Tendsto (fun p : B.H × ℂ => p.1) l (𝓝 v) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  exact (((tendsto_const_nhds.inner hV).div hs hn).prodMk_nhds
    ((hu.inner hV).div hs hn)).mono_right (nhds_le_uniformity _)

include hμ hhol in
theorem holo_vector (L : B.H →L[ℂ] ℂ) :
    MDiff (fun z : ℍ => L (B.π (point z) B.vector) / (Real.sqrt z.im : ℂ)) := by
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℂ B.H).surjective L
  let _ := B.dense.nhdsWithin_neBot v
  apply UpperHalfPlane.mdifferentiable_iff.mpr
  apply (B.holo_pass v).differentiableOn _ isOpen_upperHalfPlaneSet
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨f,rfl⟩ := hu
  exact UpperHalfPlane.mdifferentiable_iff.mp (B.holo_dense μ hμ hhol f)

end
end Level23.Adelic.Uniform.Form

open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold
namespace Level23.Adelic.Uniform.Form
open Arch
noncomputable section

variable {D : Datum} (B : Form D)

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
    π_vector,weight_one D _ hp hk,map_smul,map_smul,map_smul,smul_eq_mul]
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
end Level23.Adelic.Uniform.Form

open UpperHalfPlane
open scoped Manifold
namespace Level23.Adelic.Uniform
noncomputable section

theorem weak_holomorphic (D : Datum) (L : (petersson D).H →L[ℂ] ℂ) :
    MDiff (fun z : ℍ => L ((petersson D).π (point z) (petersson D).vector) / (Real.sqrt z.im : ℂ)) :=
  (petersson D).holo_vector Automorphic.volume23 (fun _ _ => rfl) (point_holomorphic D) L

theorem arch_mean (D : Datum) : (petersson D).ArchMean :=
  (petersson D).arch_cancel (weak_holomorphic D)

end
end Level23.Adelic.Uniform
