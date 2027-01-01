module

public import Level23.FamThetaLawFricke
public import Level23.FamRational

/-!
Weight-one slash law for positive lower-left entry divisible by the level.
The Gauss multiplier at a = 1 is determined by the lower shear, with no
choice of a Gauss-sum square root. Dividing by that multiplier reduces
the general slash law to a finite change-of-phase calculation.
-/
@[expose] public section
open Real Complex Filter Topology
open UpperHalfPlane hiding I
open scoped Manifold ModularForm MatrixGroups
namespace Level23.Artin.CubicFamily.Form
noncomputable section

variable {N : ℕ} (f : Form (N : ℝ))

theorem theta_rat (a : ℤ) (c : ℕ) (t : ℝ) (z : ℍ)
    (hz : (z:ℂ) = (a:ℂ) / c + I*t) :
    f.theta z = ∑' p, FamPoisson.ratTerm f.A f.B f.C a c t p := by
  refine tsum_congr fun p => ?_
  rw [thetaTerm,hz,FamPoisson.ratTerm,← f.cast]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem det_mod (γ : SL(2,ℤ)) (c : ℕ) (hc : γ 1 0 = (c:ℤ)) :
    (γ 0 0 : ZMod c) * γ 1 1 = 1 := by
  have h := γ.property
  rw [Matrix.det_fin_two,hc] at h
  have hh := congrArg (Int.cast : ℤ → ZMod c) h
  simpa using hh

theorem denom_rat (γ : SL(2,ℤ)) (c : ℕ) [NeZero c] (t : ℝ) (z : ℍ)
    (hc : γ 1 0 = (c:ℤ)) (hz : (z:ℂ) = ((-γ 1 1:ℤ):ℂ) / c + I*t) :
    (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) = (c:ℂ) * I * t := by
  have h : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  rw [hc,hz,Int.cast_natCast,Int.cast_neg]
  field_simp
  ring

theorem smul_rat (γ : SL(2,ℤ)) (c : ℕ) [NeZero c] (t : ℝ) (ht : 0 < t) (z : ℍ)
    (hc : γ 1 0 = (c:ℤ)) (hz : (z:ℂ) = ((-γ 1 1:ℤ):ℂ) / c + I*t) :
    ((γ • z : ℍ) : ℂ) = (γ 0 0 : ℂ) / c + I * Complex.ofReal (1 / ((c:ℝ)^2*t)) := by
  have h : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  have he := γ.property
  rw [Matrix.det_fin_two,hc] at he
  have h' : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * c = 1 := by exact_mod_cast he
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,ofReal_intCast]
  rw [denom_rat γ c t z hc hz,hz,Int.cast_neg]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  linear_combination -h'

theorem theta_slash_row (hn : 0 < N) (γ : SL(2,ℤ)) (c : ℕ) [NeZero c]
    (hc : γ 1 0 = (c:ℤ)) (hl : N ∣ c) (t : ℝ) (ht : 0 < t)
    (z : ℍ) (hz : (z:ℂ) = ((-γ 1 1:ℤ):ℂ) / c + I*t) :
    (f.theta ∣[(1:ℤ)] γ) z =
    (gaussBinary f.A f.B f.C (γ 0 0) c / ((c:ℂ)*I*↑(Real.sqrt N))) * f.theta z := by
  have h : 0 < (c:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have he := f.rational hn (t := 1/((c:ℝ)^2*t)) (by positivity)
    (γ 0 0) (γ 1 1) c hl (det_mod γ c hc)
  rw [show 1 / ((c:ℝ)^2 * (1/((c:ℝ)^2*t))) = t by field_simp,
    show 1 / ((c:ℝ)^2 * Real.sqrt N * (1/((c:ℝ)^2*t))) =
      t / Real.sqrt N by field_simp] at he
  rw [ModularForm.SL_slash_apply, zpow_neg_one]
  change f.theta (γ • z) * ((γ 1 0 : ℂ)*z + (γ 1 1:ℂ))⁻¹ = _
  rw [denom_rat γ c t z hc hz,f.theta_rat _ _ _ _ (smul_rat γ c t ht z hc hz),
      f.theta_rat _ _ _ _ hz,he,ofReal_div]
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp

theorem theta_slash_gauss (hn : 0 < N) (γ : SL(2,ℤ)) (c : ℕ) [NeZero c]
    (hc : γ 1 0 = (c:ℤ)) (hl : N ∣ c) :
    f.theta ∣[(1:ℤ)] γ =
      (gaussBinary f.A f.B f.C (γ 0 0) c / ((c:ℂ)*I*↑(Real.sqrt N))) • f.theta := by
  have hm := f.theta_holomorphic (by exact_mod_cast hn)
  refine eq_on_ray (hm.slash 1 (γ : GL (Fin 2) ℝ)) (hm.const_smul _)
    ((-γ 1 1:ℤ) / (c:ℝ)) ?_
  intro t ht
  apply f.theta_slash_row hn γ c hc hl t ht
  rw [ofComplex_apply_of_im_pos (by simpa using ht)]
  simp

/-- Determine the principal multiplier by comparing the slash formula
with the shear identity. The value at i is strictly positive. -/
theorem gauss_one (hn : 0 < N) (c : ℕ) [NeZero c] (hl : N ∣ c) :
    gaussBinary f.A f.B f.C 1 c = (c:ℂ)*I*↑(Real.sqrt N) := by
  let γ : SL(2,ℤ) := ⟨!![1,0;(c:ℤ),1],by simp [Matrix.det_fin_two]⟩
  have hg := f.theta_slash_gauss hn γ c rfl hl
  obtain ⟨k,hk⟩ := hl
  have hγ := f.theta_shear hn γ k rfl rfl (by change (c:ℤ) = _; exact_mod_cast hk) rfl
  rw [hγ,show γ 0 0 = 1 from rfl] at hg
  have he := congrFun hg UpperHalfPlane.I
  rw [Pi.smul_apply,smul_eq_mul] at he
  have hs : (↑(Real.sqrt N):ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hq := mul_right_cancel₀ (f.theta_nonzero_at_I (by exact_mod_cast hn))
    (he.symm.trans (one_mul _).symm)
  exact (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hc I_ne_zero) hs)).mp hq

theorem theta_slash_ratio (hn : 0 < N) (γ : SL(2,ℤ)) (c : ℕ) [NeZero c]
    (hc : γ 1 0 = (c:ℤ)) (hl : N ∣ c) (w : ℂ)
    (hw : gaussBinary f.A f.B f.C (γ 0 0) c = w * gaussBinary f.A f.B f.C 1 c) :
    f.theta ∣[(1:ℤ)] γ = w • f.theta := by
  have hs : (↑(Real.sqrt N):ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  rw [f.theta_slash_gauss hn γ c hc hl,hw,f.gauss_one hn c hl,
    mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero hc' I_ne_zero) hs)]

end
end Level23.Artin.CubicFamily.Form
