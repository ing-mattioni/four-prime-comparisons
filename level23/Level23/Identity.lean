module
public import Level23.Comparison

@[expose] public section

/-!
Recovering the sign and the actual eta product.
The finite products, local uniform convergence argument and derivative
calculation adapt @evnsnclr's proof of mo-131814 (Apache-2.0, see LICENSE
and NOTICE) from the square to the weight-one product itself.
-/
open UpperHalfPlane OMA.P_mo_398280_R1_H4 OMA.Mo131814 OMA.S_mo_131814
open Polynomial Filter ModularForm
open scoped Topology
namespace Level23
noncomputable section

/-- The coefficient stabilizes when all factors up to the requested degree have entered. -/
def e (n : ℕ) : ℤ := (etaTrunc n).coeff n

theorem stable {n m : ℕ} (h : n ≤ m) : (etaTrunc m).coeff n = e n := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hfac : etaTrunc (m+1) =
        etaTrunc m * (1 - X ^ (m+1)) * (1 - X ^ (23*(m+1))) := by
      simp [etaTrunc, Finset.prod_range_succ, mul_assoc]
    rw [hfac, coeff_mul_factor]
    simp [shiftDiff, show ¬23*(m+1) ≤ n by omega, coeff_mul_factor,
      show ¬m+1 ≤ n by omega, ih]

lemma e_one : e 1 = 1 := by
  have hf : etaTrunc 1 = X * (1-X^1) * (1-X^23) := by
    simp [etaTrunc, mul_assoc]
  rw [e, hf, coeff_mul_factor]
  norm_num [shiftDiff, coeff_mul_factor]

lemma formal_identity : PowerSeries.mk b = PowerSeries.mk (fun n ↦ (e n : ℂ)) := by
  have hs : (PowerSeries.mk b)^2 = (PowerSeries.mk (fun n ↦ (e n : ℂ)))^2 := by
    apply PowerSeries.ext
    intro n
    simp only [sq, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    change conv b b n = _
    rw [← square_coeff, (coordinates n).2, etaCoeff, sq, Polynomial.coeff_mul]
    push_cast
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have h : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [stable (n := ij.1) (m := n) (by omega), stable (n := ij.2) (m := n) (by omega)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · exact he
  · have h := congrArg (PowerSeries.coeff 1) he
    norm_num [b_one, e_one] at h

theorem theta_eta_coeff (n : ℕ) : b n = (e n : ℂ) := by
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) formal_identity

private noncomputable def singleQ (q : ℂ) : ℂ :=
  (q * (∏' j : ℕ, (1 - q ^ (j + 1))) * (∏' j : ℕ, (1 - (q ^ 23) ^ (j + 1))))

private theorem single_q (z : ℍ) :
    (ModularForm.eta z * ModularForm.eta (23 * (z : ℂ))) =
      singleQ (Function.Periodic.qParam 1 z) := by
  have hq : Function.Periodic.qParam 1 (23 * (z : ℂ)) =
      Function.Periodic.qParam 1 z ^ 23 := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]
    push_cast
    ring
  have hs : Function.Periodic.qParam 24 (z : ℂ) *
      Function.Periodic.qParam 24 (23 * (z : ℂ)) = Function.Periodic.qParam 1 z := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  unfold ModularForm.eta singleQ
  simp only [ModularForm.eta_q, hq]
  rw [← hs]
  ring

private theorem singleQ_limit :
    TendstoLocallyUniformlyOn (fun m (q : ℂ) ↦ aeval q (etaTrunc m))
      singleQ atTop (Metric.ball 0 1) := by
  have h1 := multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
    |>.tendstoLocallyUniformlyOn_finsetRange
  have hmaps : Set.MapsTo (fun q : ℂ ↦ q ^ 23) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro q hq
    rw [mem_ball_zero_iff] at hq ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have h2 := h1.comp (fun q : ℂ ↦ q ^ 23) hmaps (by fun_prop)
  have hc1 := differentiableOn_tprod_one_sub_pow.continuousOn
  have hc2 := hc1.comp (continuousOn_id.pow 23) hmaps
  have hid : TendstoLocallyUniformlyOn (fun _ : ℕ ↦ (id : ℂ → ℂ)) id atTop
      (Metric.ball 0 1) := by
    intro u hu x hx
    exact ⟨Set.univ, univ_mem, .of_forall fun m y _ ↦ refl_mem_uniformity hu⟩
  have h12 := (hid.mul₀ h1 continuousOn_id hc1).mul₀ h2 (continuousOn_id.mul hc1) hc2
  refine h12.congr ?_ |>.congr_right ?_
  · intro m q _
    simp [etaTrunc, Finset.prod_mul_distrib, pow_mul, mul_assoc]
  · intro q _
    simp [singleQ]


private lemma deriv_single (n : ℕ) :
    iteratedDeriv n singleQ 0 = (n.factorial : ℂ) * (e n : ℂ) := by
  have hlim (k : ℕ) : TendstoLocallyUniformlyOn
      (fun m ↦ iteratedDeriv k (fun q : ℂ ↦ aeval q (etaTrunc m)))
      (iteratedDeriv k singleQ) atTop (Metric.ball 0 1) := by
    induction k with
    | zero =>
      simpa only [iteratedDeriv_zero] using singleQ_limit
    | succ k ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (Filter.Eventually.of_forall (fun m ↦ by
        rw [iteratedDeriv_aeval_eq]
        exact Polynomial.differentiableOn_aeval _)) Metric.isOpen_ball
  have h0 := (hlim n).tendsto_at (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
  have he : (fun m ↦ iteratedDeriv n (fun q : ℂ ↦ aeval q (etaTrunc m)) 0)
      =ᶠ[atTop] fun _ ↦ (n.factorial : ℂ) * (e n : ℂ) := by
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [iteratedDeriv_aeval_eq]
    dsimp only
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero,
      Polynomial.coeff_iterate_derivative]
    simp [Nat.descFactorial_self, stable hm]

  exact tendsto_nhds_unique h0 (tendsto_const_nhds.congr' he.symm)

theorem theta_eta (z : ℍ) :
    fFun z = ModularForm.eta z * ModularForm.eta (23 * (z : ℂ)) := by
  have hmaps : Set.MapsTo (fun q : ℂ ↦ q ^ 23) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro q hq
    rw [mem_ball_zero_iff] at hq ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hd : DifferentiableOn ℂ singleQ (Metric.ball 0 1) := by
    have h := differentiableOn_tprod_one_sub_pow
    exact (differentiableOn_id.mul h).mul (h.comp (differentiableOn_id.pow 23) hmaps)
  have hz : Function.Periodic.qParam 1 z ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (Function.Periodic.norm_qParam_lt_one one_pos z.im_pos)
  rw [single_q]
  apply (b_series z).unique
  refine (Complex.hasSum_taylorSeries_on_ball hd hz).congr_fun fun n ↦ ?_
  rw [deriv_single, theta_eta_coeff, sub_zero]
  simp only [smul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

end
end Level23
