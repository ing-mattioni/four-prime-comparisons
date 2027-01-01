module
public import Level23.FamTheta
public import Level23.FamAnalytic
public import Level23.Profile

/-! Termwise Mellin transform and rapid decay at infinity, without modularity. -/
@[expose] public section
open Complex Filter Topology MeasureTheory Asymptotics
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter) (D : ℤ)
def vertical (t : ℝ) := discSeries m D (Real.exp (-2 * Real.pi * t))
def ray (N t : ℝ) := vertical m D (t / Real.sqrt N)
def width (N : ℝ) := Real.sqrt N / (2 * Real.pi)

theorem vertical_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (fourier m D n : ℂ) * (Real.exp (-2 * Real.pi * t * n) : ℂ))
      (vertical m D t) := by
  have h : ‖(Real.exp (-2 * Real.pi * t) : ℂ)‖ < 1 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by have := Real.pi_pos; linarith) ht
  refine (disc_sum m D h).congr_fun ?_
  intro n
  rw [mul_comm _ (n : ℝ),Real.exp_nat_mul, ofReal_pow]

theorem vertical_theta (t : ℝ) (ht : 0 < t) :
    vertical m D t = theta m D ⟨I * t,by simpa using ht⟩ := by
  unfold vertical theta OMA.Mo131814.qOne Function.Periodic.qParam
  rw [ofReal_exp]
  congr 2
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem vertical_continuous : ContinuousOn (vertical m D) (Set.Ioi 0) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have h : ‖(Real.exp (-2 * Real.pi * t) : ℂ)‖ < 1 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by have := Real.pi_pos; linarith) ht
  have he : (Real.exp (-2 * Real.pi * t) : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.coe_one,Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
    exact h
  exact ((disc_analytic m D).analyticAt_of_mem he).continuousAt.comp
    (f := fun t => (Real.exp (-2 * Real.pi * t) : ℂ)) (by fun_prop)

variable {N : ℝ} (hN : 0 < N)
include hN

theorem width_pos : 0 < width N := by unfold width; positivity

theorem ray_integrable : LocallyIntegrableOn (ray m D N) (Set.Ioi 0) := by
  refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
  exact (vertical_continuous m D).comp
    (f := fun t => t / Real.sqrt N) (by fun_prop) (fun _ ht => div_pos ht (by positivity))

theorem ray_decay (r : ℝ) : ray m D N =O[atTop] (fun t : ℝ => t ^ r) := by
  have hz : discSeries m D 0 = 0 := by
    simp [discSeries,zero_pow_eq,fourier_zero]
  have hb := (disc_analytic m D).analyticAt.differentiableAt.isBigO_sub
  simp only [hz,sub_zero] at hb
  let c := 2 * Real.pi / Real.sqrt N
  have hc : 0 < c := by unfold c; positivity
  have h := isLittleO_exp_neg_mul_rpow_atTop hc r
  have hq : Tendsto (fun t => (Real.exp (-c * t) : ℂ)) atTop (𝓝 0) := by
    have hu := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const hc)
    rw [← ofReal_zero]
    refine (continuous_ofReal.continuousAt.tendsto.comp hu).congr ?_
    intro t
    simp [mul_comm]
  refine (EventuallyEq.isBigO ?_).trans ((hb.comp_tendsto hq).trans ?_)
  · filter_upwards with t
    change discSeries m D (Real.exp (-2 * Real.pi * (t / Real.sqrt N))) =
      discSeries m D (Real.exp (-c * t))
    unfold c
    congr 3
    ring
  · rw [← isBigO_norm_left]
    simpa only [Function.comp_def, norm_real] using h.isBigO.norm_left

theorem ray_series (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (fourier m D n : ℂ) * ↑(Real.exp (-(n / width N) * t)))
      (ray m D N t) := by
  refine (vertical_sum m D (div_pos ht (by positivity : 0 < Real.sqrt N))).congr_fun ?_
  intro n
  unfold width
  rw [div_div_eq_mul_div]
  congr 3
  ring

private lemma scaled_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖(fourier m D n : ℂ)‖ / ((n : ℝ) / width N) ^ s.re) := by
  have hh := series_summable m D hs
  rw [LSeriesSummable, ← summable_norm_iff] at hh
  convert! hh.mul_left (width N ^ s.re) using 1
  ext n
  rw [LSeries.norm_term_eq, Real.div_rpow (Nat.cast_nonneg _) (width_pos hN).le]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fourier_zero]
  · rw [ite_eq_right hn, div_div_eq_mul_div]
    ring

theorem ray_mellin_eq {s : ℂ} (hs : 1 < s.re) :
    mellin (ray m D N) s = ((width N : ℂ) ^ s) * Complex.Gamma s * seriesL m D s := by
  have hpos : 0 < s.re := lt_trans zero_lt_one hs
  have hne : s ≠ 0 := fun h ↦ (by simp [h] at hpos)
  have hp (n : ℕ) : (fourier m D n : ℂ) = 0 ∨ 0 < (n : ℝ) / width N := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [fourier_zero]
    · exact Or.inr (div_pos (by positivity) (width_pos hN))
  have h := hasSum_mellin hp hpos (ray_series m D hN) (scaled_summable m D hN hs)
  rw [← h.tsum_eq, seriesL, LSeries, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero' hne, ofReal_div,
    div_cpow_ofReal_nonneg (Nat.cast_nonneg n) (width_pos hN).le, ofReal_natCast,
    div_div_eq_mul_div]
  ring

end
end Level23.Artin.CubicFamily
