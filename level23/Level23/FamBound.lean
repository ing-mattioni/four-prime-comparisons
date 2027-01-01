module
public import Level23.FamLatticeTheta
public import Level23.FamCuspLaw

/-! Uniform bounds for translates at every cusp from linear growth
at small height. We first use normality to reduce the real part. -/
@[expose] public section
open UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm
namespace Level23.Artin.CubicFamily.Cusp
noncomputable section

variable {N : ℕ} {f : ℍ → ℂ}

theorem shift_invariant (hf : ∀ γ : SL(2,ℤ), γ ∈ Gamma1 N → (f ∣[(1:ℤ)] γ) = f)
    (γ : SL(2,ℤ)) (k : ℤ) (hk : (N:ℤ) ∣ k) (z : ℍ) :
    (f ∣[(1:ℤ)] γ) (T ^ k • z) = (f ∣[(1:ℤ)] γ) z := by
  have ht : T ^ k ∈ Gamma N := by simpa using ModularGroup_T_pow_mem_Gamma (N:ℤ) k hk
  have h := (Gamma_normal N).conj_mem _ ht γ
  have h1 : γ * T ^ k * γ⁻¹ ∈ Gamma1 N := by
    obtain ⟨ha,_,hc,hd⟩ := Gamma_mem.mp h
    exact (Gamma1_mem _ _).mpr ⟨ha,hd,hc⟩
  have he : (f ∣[(1:ℤ)] γ) ∣[(1:ℤ)] (T ^ k) = f ∣[(1:ℤ)] γ := by
    rw [← SlashAction.slash_mul,← inv_mul_cancel_right (γ * T ^ k) γ,
      SlashAction.slash_mul,hf _ h1]
  have h0 := congrFun he z
  have hd : UpperHalfPlane.denom (T ^ k : SL(2,ℤ)) z = 1 := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.coe_T_zpow]
  rwa [ModularForm.SL_slash_apply,hd,one_zpow,mul_one] at h0

theorem denom_lower (γ : SL(2,ℤ)) (z : ℍ) (hz : 1 ≤ z.im) :
    1 ≤ ‖UpperHalfPlane.denom γ z‖ := by
  rw [ModularGroup.denom_apply]
  by_cases hc : γ 1 0 = 0
  · have hd : γ 1 1 ≠ 0 := by
      intro hd
      have := det γ
      simp [hc,hd] at this
    simp only [hc,Int.cast_zero,zero_mul,zero_add,Complex.norm_intCast]
    exact_mod_cast (show 1 ≤ |γ 1 1| by have := abs_pos.mpr hd; omega)
  apply le_trans _ (Complex.abs_im_le_norm _)
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero,coe_im, abs_mul,abs_of_pos z.im_pos]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ |γ 1 0| by have := abs_pos.mpr hc; omega)) hz

def factor (N : ℕ) (γ : SL(2,ℤ)) : ℝ := ‖(γ 1 0 : ℂ)‖ * (N+1) + ‖(γ 1 1 : ℂ)‖

theorem denom_upper (γ : SL(2,ℤ)) (z : ℍ) (hz : 1 ≤ z.im) (hx : |z.re| ≤ N) :
    ‖UpperHalfPlane.denom γ z‖ ≤ factor N γ * z.im := by
  rw [ModularGroup.denom_apply,factor,add_mul,mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ (le_mul_of_one_le_right (norm_nonneg _) hz))
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) (norm_nonneg _)
  rw [coe_im,coe_re,abs_of_pos z.im_pos,add_mul,one_mul]
  exact add_le_add_left (hx.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hz)) _

theorem bounded_slash (hn : 0 < N)
    (hf : ∀ γ : SL(2,ℤ), γ ∈ Gamma1 N → (f ∣[(1:ℤ)] γ) = f)
    (hg : ∃ B : ℝ, 0 < B ∧ ∀ z : ℍ, ‖f z‖ ≤ B * (1 + 1/z.im))
    (γ : SL(2,ℤ)) : IsBoundedAtImInfty (f ∣[(1:ℤ)] γ) := by
  obtain ⟨B,hB,h⟩ := hg
  rw [isBoundedAtImInfty_iff]
  refine ⟨B * (1 + factor N γ),1,fun u hu => ?_⟩
  let k := -(N:ℤ) * ⌊u.re / N⌋
  let z := T ^ k • u
  have hz : 1 ≤ z.im := by rw [show z = T ^ k • u from rfl, im_T_zpow_smul]; exact hu
  have hp : 0 < (N:ℝ) := by positivity
  have hx : |z.re| ≤ N := by
    have h1 := (le_div_iff₀ hp).mp (Int.floor_le (u.re/N))
    have h2 := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (u.re/N))
    change |(T ^ k • u).re| ≤ _
    rw [re_T_zpow_smul,abs_le]
    unfold k
    push_cast
    constructor <;> linarith
  rw [← shift_invariant hf γ k (dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _) u,
    ModularForm.SL_slash_apply,zpow_neg_one,← div_eq_mul_inv,norm_div]
  let w := ‖UpperHalfPlane.denom γ z‖
  have hw : 1 ≤ w := denom_lower γ z hz
  have hw' : 0 < w := by linarith
  have h1 : (γ • z).im = z.im / w^2 := by
    rw [ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq]
  refine (div_le_div_of_nonneg_right (h (γ • z)) hw'.le).trans ?_
  rw [h1, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hB.le
  have he : (1 + 1 / (z.im / w^2)) / w = 1/w + w/z.im := by
    have := z.im_pos
    field_simp
  change (1 + 1 / (z.im / w^2)) / w ≤ _
  rw [he]
  exact add_le_add ((div_le_iff₀ hw').mpr (by simpa using hw))
    ((div_le_iff₀ z.im_pos).mpr (denom_upper γ z hz hx))

end
end Level23.Artin.CubicFamily.Cusp
