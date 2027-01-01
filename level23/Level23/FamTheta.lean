module
public import Level23.FamCoefficients
public import Level23.HeckeSeries

/-!
The normalized generating series on the upper half plane. Its definition
uses only rational prime arithmetic. A second expression, as the theta
series of an ideal class character, is supplied by the weighted sieve.
-/
@[expose] public section
open UpperHalfPlane OMA.Mo131814 Filter Topology NumberField
open scoped Classical Manifold
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter) (D : ℤ)
def discSeries (q : ℂ) := ∑' n : ℕ, (fourier m D n : ℂ) * q ^ n
def theta (z : ℍ) := discSeries m D (qOne z)

theorem disc_sum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (fourier m D n : ℂ) * q ^ n) (discSeries m D q) := by
  apply Summable.hasSum
  rw [← summable_norm_iff]
  refine (summable_norm_pow_mul_geometric_of_norm_lt_one 1 hq).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  simp only [norm_mul, pow_one, Complex.norm_natCast, Complex.norm_intCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have := (estimate m D n).trans (Int.ofNat_le.mpr (Nat.card_divisors_le_self n))
  exact_mod_cast this

theorem disc_analytic :
    HasFPowerSeriesOnBall (discSeries m D)
      (.ofScalars ℂ (fun n => (fourier m D n : ℂ))) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    lift r to NNReal using hr.ne_top
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using
      (disc_sum m D (q := (r : ℝ)) (by simpa using hr)).summable.norm
  · simp
  · intro y hy
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
    simpa [mul_comm] using disc_sum m D hy

theorem theta_sum (z : ℍ) :
    HasSum (fun n : ℕ => (fourier m D n : ℂ) * qOne z ^ n) (theta m D z) :=
  disc_sum m D (Function.Periodic.norm_qParam_lt_one one_pos z.im_pos)

theorem theta_holomorphic : MDiff (theta m D) := by
  intro z
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  have he : qOne z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.coe_one,Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
    exact Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  have hf := ((disc_analytic m D).analyticAt_of_mem he).differentiableAt
  have hq : DifferentiableAt ℂ qOne (z : ℂ) := Function.Periodic.differentiable_qParam _
  refine (hf.comp (z : ℂ) hq).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with u hu
  simp only [Function.comp_apply,ofComplex_apply_of_im_pos hu,theta]

theorem theta_limit : Tendsto (theta m D) atImInfty (𝓝 0) := by
  have h := tendsto_atImInfty_of_hasSum_qExpansion (c := fun n => (fourier m D n : ℂ))
    one_pos (theta_sum m D)
  simpa only [fourier_zero,Int.cast_zero] using h

theorem theta_period : Function.Periodic (theta m D ∘ ofComplex) (1 : ℝ) := by
  intro w
  rw [Complex.ofReal_one]
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w+1).im := by simpa using hw
    simp only [Function.comp_apply,ofComplex_apply_of_im_pos hw,ofComplex_apply_of_im_pos hw',
      theta, qOne, Function.Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one,
      Complex.exp_add, Complex.exp_two_pi_mul_I]
  · have hw' : (w+1).im ≤ 0 := by simpa using le_of_not_gt hw
    simp only [Function.comp_apply,ofComplex_apply_of_im_nonpos hw',
      ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

theorem theta_qexpansion (n : ℕ) :
    (qExpansion 1 (theta m D)).coeff n = (fourier m D n : ℂ) := by
  have hb := isBoundedAtImInfty_of_hasSum_qExpansion
    (c := fun n => (fourier m D n : ℂ)) one_pos (theta_sum m D)
  exact (qExpansion_coeff_unique (⟨theta m D,(theta_holomorphic m D).continuous⟩ : C(ℍ, ℂ)) (c := fun n => (fourier m D n : ℂ)) one_pos
    (analyticAt_cuspFunction_zero one_pos (theta_period m D) (theta_holomorphic m D) hb)
    (by intro z; simp only [smul_eq_mul]; exact theta_sum m D z) n).symm

theorem theta_normalized : (qExpansion 1 (theta m D)).coeff 1 = 1 := by
  rw [theta_qexpansion,fourier_one,Int.cast_one]

theorem theta_nonzero : theta m D ≠ 0 := by
  intro h
  have he := theta_normalized m D
  rw [h] at he
  simp [UpperHalfPlane.qExpansion_zero] at he

theorem theta_ideal_series {K : Type} [Field K] [NumberField K]
    {c : ClassGroup (𝓞 K) →* ℂ} (h : LocalEquality m D c) (z : ℍ) :
    HasSum (fun n => thetaCoeff c n * qOne z ^ n) (theta m D z) := by
  simp_rw [theta_coefficients m D h]
  exact theta_sum m D z

end
end Level23.Artin.CubicFamily
