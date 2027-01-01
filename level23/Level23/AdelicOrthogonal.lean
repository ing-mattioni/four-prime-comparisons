module
public import Level23.AdelicCuspidal
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Extract an individual Fourier coefficient on the compact adelic quotient.
The Haar measure is arbitrary, so the volume of the quotient is explicit.
-/
@[expose] public section
open MeasureTheory Filter
open scoped ComplexConjugate
namespace Level23.Adelic
noncomputable section

variable (ψ : ℤ → CircleA → ℂ)
    (hm : ∀ n a b, ψ n (a + b) = ψ n a * ψ n b)
    (hr : ∀ (n : ℤ) (t : ℝ), ψ n (πA (embedReal t)) =
      Complex.exp (2 * Real.pi * Complex.I * n * t))
    (hu : ∀ n a, ‖ψ n a‖ = 1)
    (hc : ∀ n, Continuous (ψ n))
    (ν : Measure CircleA) [IsFiniteMeasure ν] [ν.IsAddLeftInvariant]

include hr in
theorem distinct_frequency {n m : ℤ} (hne : n ≠ m) :
    ∃ a : CircleA, ψ n a ≠ ψ m a := by
  let t : ℝ := (2 * ((n : ℝ) - m))⁻¹
  refine ⟨πA (embedReal t),?_⟩
  rw [hr,hr]
  intro he
  have hn : (n : ℂ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have heq : 2 * Real.pi * Complex.I * n * t - 2 * Real.pi * Complex.I * m * t =
      Real.pi * Complex.I := by
    simp only [t,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sub,
      Complex.ofReal_intCast]
    field_simp
  have h := Complex.exp_pi_mul_I
  rw [← heq,Complex.exp_sub,he,div_self (Complex.exp_ne_zero _)] at h
  norm_num at h

omit [IsFiniteMeasure ν] in
include hm hr hu in
theorem haar_orthogonal {n m : ℤ} (hne : n ≠ m) :
    (∫ a, ψ n a * conj (ψ m a) ∂ν) = 0 := by
  obtain ⟨b,hb⟩ := distinct_frequency ψ hr hne
  have h := integral_add_left_eq_self (μ := ν) (fun a => ψ n a * conj (ψ m a)) b
  have hh (a) : ψ n (b + a) * conj (ψ m (b + a)) =
      (ψ n b * conj (ψ m b)) * (ψ n a * conj (ψ m a)) := by
    rw [hm,hm,map_mul]; ring
  simp_rw [hh] at h
  rw [integral_const_mul] at h
  have hunit : ψ m b * conj (ψ m b) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
  have hne' : ψ n b * conj (ψ m b) ≠ 1 := by
    rw [← hunit]
    exact fun he => hb (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hunit) he)
  by_contra hn
  apply hne'
  apply mul_right_cancel₀ hn
  rw [h,one_mul]

include hm hr hu hc in
theorem extract_coefficient (b : ℤ → ℂ) (f : CircleA → ℂ)
    (hex : ∀ a, HasSum (fun n => b n * ψ n a) (f a)) (m : ℤ) :
    (∫ a, f a * conj (ψ m a) ∂ν) = ν.real Set.univ • b m := by
  let F (n : ℤ) (a : CircleA) := b n * ψ n a * conj (ψ m a)
  have hnorm (n a) : ‖F n a‖ = ‖b n‖ := by simp [F,hu]
  have hs : Summable (fun n => ‖b n‖) := by
    simpa [norm_mul,hu] using (hex 0).summable.norm
  have hh : HasSum (fun n => ∫ a, F n a ∂ν) (∫ a, f a * conj (ψ m a) ∂ν) := by
    refine hasSum_integral_of_dominated_convergence (F := F)
      (f := fun a => f a * conj (ψ m a)) (fun n _ => ‖b n‖)
      (fun n => ?_) (fun n => Eventually.of_forall fun a => (hnorm n a).le)
      (Eventually.of_forall fun _ => hs) (integrable_const _) ?_
    · exact ((continuous_const.mul (hc n)).mul (hc m).star).aestronglyMeasurable
    · exact Eventually.of_forall fun a => (hex a).mul_right _
  rw [← hh.tsum_eq,tsum_eq_single m]
  · have H (a) : F m a = b m := by
      unfold F
      rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
      simp
    simp_rw [H,integral_const]
  · intro n hn
    simp only [F,mul_assoc,integral_const_mul,haar_orthogonal ψ hm hr hu ν hn,mul_zero]

end
end Level23.Adelic
