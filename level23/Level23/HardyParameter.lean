module
public import Level23.HardyWeil
public import Level23.ArtinCompletion

/-! The two-dimensional real parameter through W_R/Cˣ. The same parity
exponents diagonalize it and determine its two real gamma factors. -/
@[expose] public section
open scoped ComplexConjugate
namespace Level23
noncomputable section

namespace WReal

def lift {M : Type*} [Monoid M] (t : M) (ht : t*t = 1) : WReal →* M where
  toFun x := if component x then t else 1
  map_one' := rfl
  map_mul' x y := by
    rw [component_mul]
    cases component x <;> cases component y <;> simp [ht]

theorem lift_apply {M : Type*} [Monoid M] (t : M) (ht : t*t = 1) (x : WReal) :
    lift t ht x = if component x then t else 1 := rfl

theorem lift_continuous {M : Type*} [Monoid M] [TopologicalSpace M] (t : M) (ht : t*t = 1) :
    Continuous (lift t ht) :=
  (show Continuous (fun b : Bool => if b then t else 1) from continuous_of_discreteTopology).comp
    component_continuous

def sign : WReal →* ℂ := lift (-1) (by simp)

theorem exchange_order : Artin.exchange * Artin.exchange = 1 := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply,Artin.exchange_apply,Artin.exchange_apply]
  funext i
  fin_cases i <;> rfl

def parameter : Representation ℂ WReal Artin.V := lift Artin.exchange exchange_order

theorem parameter_connected (z : ℂˣ) : parameter (embed z) = 1 := rfl
theorem parameter_j : parameter j = Artin.exchange := rfl

theorem parameter_continuous (x : Artin.V) : Continuous (fun w => parameter w x) :=
  (show Continuous (fun b : Bool => if b then Artin.exchange x else x) from
    continuous_of_discreteTopology).comp component_continuous |>.congr (by
      intro w
      simp only [Function.comp_def,parameter,lift_apply]
      cases component w <;> rfl)

def basisChange : Artin.V →ₗ[ℂ] Artin.V where
  toFun x := ![x 0 + x 1, x 0 - x 1]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [mul_add,mul_sub]

theorem basisChange_apply (x : Artin.V) : basisChange x = ![x 0 + x 1,x 0 - x 1] := rfl

theorem basisChange_bijective : Function.Bijective basisChange := by
  suffices hi : Function.Injective basisChange from ⟨hi,(LinearMap.injective_iff_surjective).mp hi⟩
  intro x y he
  rw [basisChange_apply,basisChange_apply] at he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp at h0 h1
  funext i
  fin_cases i
  · change x 0 = y 0
    linear_combination (h0 + h1) / 2
  · change x 1 = y 1
    linear_combination (h0 - h1) / 2

def parityBasis : Artin.V ≃ₗ[ℂ] Artin.V := LinearEquiv.ofBijective basisChange basisChange_bijective

def exponent : Fin 2 → ℕ := ![0,1]

theorem parity_action (w : WReal) (x : Artin.V) :
    parameter w (parityBasis x) = parityBasis (fun i => (sign w)^exponent i * x i) := by
  change parameter w (basisChange x) = basisChange _
  rw [parameter,sign,lift_apply,lift_apply,basisChange_apply,basisChange_apply]
  cases component w
  · simp
  · simp [Artin.exchange_apply,exponent,sub_eq_add_neg]

def archGamma (s : ℂ) : ℂ := ∏ i : Fin 2, Complex.Gammaℝ (s + exponent i)

theorem archGamma_eq (s : ℂ) : archGamma s = Complex.Gammaℂ s := by
  simp [archGamma,Fin.prod_univ_two,exponent,Complex.Gammaℝ_mul_Gammaℝ_add_one]

theorem archGamma_normalization (s : ℂ) :
    (↑(Real.sqrt 23) : ℂ) ^ s * archGamma s = 2 * (levelScale ^ s * Complex.Gamma s) := by
  rw [archGamma_eq,← Complex.Gammaℝ_mul_Gammaℝ_add_one,Artin.gamma_normalization]

theorem square_conjugation (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    {c : Artin.Absolute} (hc : ∀ x, ι (c x) = conj (ι x)) : c * c = 1 := by
  apply AlgEquiv.ext
  intro x
  apply ι.injective
  change ι (c (c x)) = ι x
  rw [hc,hc,starRingEnd_self_apply]

theorem artin_parameter (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    {c : Artin.Absolute} (hc : ∀ x, ι (c x) = conj (ι x)) :
    ∃ U : Artin.V ≃ₗ[ℂ] Artin.V, ∀ w x,
      Artin.absoluteRho (lift c (square_conjugation ι hc) w) (U x) = U (parameter w x) := by
  obtain ⟨U,hU⟩ := Artin.absolute_exchange_basis ι hc
  refine ⟨U,fun w x => ?_⟩
  rw [parameter,lift_apply,lift_apply]
  cases component w
  · simp
  · exact hU x

end WReal
end
end Level23
