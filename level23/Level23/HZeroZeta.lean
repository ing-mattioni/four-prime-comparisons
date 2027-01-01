module
public import Level23.HZeroReciprocity

/-! The two simple constituents recover the zeta function with the
real and complex gamma factors in the same convention as Artin. -/
@[expose] public section
open Complex Topology NumberField Filter
namespace Level23.Reciprocity
noncomputable section
open Adelic

def completedField (s : ℂ) := 2 * completedCubicZeta s

theorem completedField_meromorphic : Meromorphic completedField :=
  (show Meromorphic (fun _ : ℂ => (2 : ℂ)) by fun_prop).mul completedCubicZeta_meromorphic

theorem completedField_reflection (s : ℂ) : completedField (1-s) = completedField s := by
  rw [completedField,completedField,cubicZeta_reflection]

theorem completedField_eq {s : ℂ} (hs : 1 < s.re) :
    completedField s = (23 : ℂ) ^ (s/2) * (Gammaℝ s * Gammaℂ s) *
      dedekindZeta CubicField.F s := by
  rw [completedField,completedCubicZeta_eq hs,← Gammaℝ_mul_Gammaℝ_add_one,Classical.scale,
    ← mul_assoc _ (Gammaℝ s) (_ * _),mul_right_comm _ (Gammaℝ s),Artin.gamma_normalization]
  ring

theorem normal_at {f : ℂ → ℂ} (hf : Meromorphic f) (s : ℂ) (ha : AnalyticAt ℂ f s) :
    normal f s = f s := by
  rw [normal,toMeromorphicNFOn_eq_toMeromorphicNFAt (meromorphicOn_univ.mpr hf) (Set.mem_univ _),
    toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt]

theorem ordinary_at (s : ℂ) (hs : s ≠ 1) : normal riemannZeta s = riemannZeta s := by
  apply normal_at zeta_meromorphic
  apply DifferentiableOn.analyticAt (s := {1}ᶜ) _ (isOpen_compl_singleton.mem_nhds hs)
  exact fun _ h => (differentiableAt_riemannZeta h).differentiableWithinAt

theorem completed_at (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    normal completedRiemannZeta s = completedRiemannZeta s := by
  apply normal_at completed_zeta_meromorphic
  apply DifferentiableOn.analyticAt (s := {0}ᶜ ∩ {1}ᶜ) _
    ((isOpen_compl_singleton.inter isOpen_compl_singleton).mem_nhds ⟨h0,h1⟩)
  exact fun _ h => (differentiableAt_completedZeta h.1 h.2).differentiableWithinAt

variable (F : Family) (σ : Place → Bool)

def productOrdinary : ℂ → ℂ :=
  (oneFactors 1).ordinary ⟨_,_,one_continues⟩ *
    (twoFactors F σ).ordinary ⟨_,_,two_continues F σ⟩

def productCompleted : ℂ → ℂ :=
  (oneFactors 1).completed ⟨_,_,one_continues⟩ *
    (twoFactors F σ).completed ⟨_,_,two_continues F σ⟩

theorem ordinary_eval :
    productOrdinary F σ = normal riemannZeta * etaL := by
  exact congrArg₂ (· * ·) ((oneFactors 1).values ⟨_,_,one_continues⟩ one_continues).1
    (((twoFactors F σ).values ⟨_,_,two_continues F σ⟩ (two_continues F σ)).1.trans
      (normal_entire etaL_entire))

theorem completed_eval :
    productCompleted F σ = normal completedRiemannZeta * Artin.completed := by
  exact congrArg₂ (· * ·) ((oneFactors 1).values ⟨_,_,one_continues⟩ one_continues).2
    (((twoFactors F σ).values ⟨_,_,two_continues F σ⟩ (two_continues F σ)).2.trans
      (normal_entire Artin.completed_entire))

theorem factorization (s : ℂ) :
    (productOrdinary F σ =ᶠ[𝓝[≠] s] cubicZeta) ∧
    (productCompleted F σ =ᶠ[𝓝[≠] s] completedField) := by
  rw [ordinary_eval,completed_eval]
  constructor
  · filter_upwards [normal_germ zeta_meromorphic s] with z hz
    rw [Pi.mul_apply,hz,cubicZeta]
  · filter_upwards [normal_germ completed_zeta_meromorphic s] with z hz
    rw [Pi.mul_apply,hz,completedField,completedCubicZeta,Artin.completed,mul_left_comm]

theorem factorization_regular {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    productOrdinary F σ s = cubicZeta s ∧ productCompleted F σ s = completedField s := by
  rw [ordinary_eval,completed_eval,Pi.mul_apply,Pi.mul_apply,ordinary_at s h1,completed_at s h0 h1]
  exact ⟨rfl,mul_left_comm _ _ _⟩

theorem product_of_ideals {s : ℂ} (hs : 1 < s.re) :
    productOrdinary F σ s = dedekindZeta CubicField.F s ∧
    productCompleted F σ s = (23 : ℂ) ^ (s/2) * (Gammaℝ s * Gammaℂ s) *
      dedekindZeta CubicField.F s := by
  have h := factorization_regular F σ (s := s)
    (by intro h; norm_num [h] at hs) (by intro h; simp [h] at hs)
  exact ⟨h.1.trans (cubicZeta_eq hs),h.2.trans (completedField_eq hs)⟩

end
end Level23.Reciprocity
