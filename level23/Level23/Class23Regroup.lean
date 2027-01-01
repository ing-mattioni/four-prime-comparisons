module
public import Level23.IdelicEuler
public import Level23.Continuation

/-!
Absolute convergence and regrouping for the quadratic field of discriminant -23.
The inverse Euler product is an unconditional product over individual finite
places, so that taking the primes in a different order does not change it.
-/
@[expose] public section
open NumberField Ideal
open scoped nonZeroDivisors Classical
namespace Level23.Artin.CubicInduction
noncomputable section

theorem below_le_norm (U : FinitePlaceD) : (below U).val ≤ U.asIdeal.absNorm := by
  generalize he : below U = p
  rcases decomposition p with ⟨_,V,h,hV,_⟩|⟨_,V,h,hV,_⟩|⟨_,V,W,_,h,hV,hW,_⟩
  · rw [← (h U).mp he, hV]
    exact Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _
  · rw [← (h U).mp he, hV]
  · rcases (h U).mp he with he'|he'
    · rw [← he',hV]
    · rw [← he',hW]

theorem summable_norm_D {σ : ℝ} (hσ : 1 < σ) :
    Summable fun U : FinitePlaceD ↦ (U.asIdeal.absNorm : ℝ) ^ (-σ) := by
  let g : Nat.Primes → ℝ := fun p ↦ 2 * (p.val : ℝ)^(-σ)
  have hg : Summable g :=
    ((Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).subtype Nat.Prime).mul_left 2
  apply summable_of_sum_le (c := ∑' p, g p) (fun _ ↦ by change 0 ≤ _; positivity)
  intro S
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image below) (g := below)
    (fun U hU => Finset.mem_image_of_mem below hU)]
  refine le_trans (Finset.sum_le_sum ?_) (hg.sum_le_tsum (S.image below)
    (fun p _ ↦ by unfold g; positivity))
  intro p _
  let T := S.filter (fun v => below v = p)
  have hcard : (T.card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_le_card (show T ⊆ above p from fun v hv ↦
      (mem_above p v).mpr (Finset.mem_filter.mp hv).2)).trans (card_above p)
  calc
    _ ≤ ∑ _v ∈ T, (p.val : ℝ) ^ (-σ) := by
      refine Finset.sum_le_sum fun U hU ↦ ?_
      have he := below_le_norm U
      rw [(Finset.mem_filter.mp hU).2] at he
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast p.property.pos)
        (by exact_mod_cast he) (by linarith)
    _ ≤ g p := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem multipliable_inv_D {s : ℂ} (hs : 1 < s.re) (f : FinitePlaceD → ℂ)
    (hf : ∀ U, ‖f U‖ = (U.asIdeal.absNorm : ℝ)^(-s.re)) :
    Multipliable (fun U ↦ (1 - f U)⁻¹) := by
  have hh : Summable (fun U ↦ ‖-f U‖) := by
    simpa only [norm_neg, hf] using summable_norm_D hs
  have hne (U : FinitePlaceD) : 1 + -f U ≠ 0 := by
    rw [← sub_eq_add_neg, sub_ne_zero]
    intro he
    have hu : 1 < (U.asIdeal.absNorm : ℝ) := by
      exact_mod_cast (below U).property.one_lt.trans_le (below_le_norm U)
    have hlt : ‖f U‖ < 1 := by
      rw [hf]
      exact Real.rpow_lt_one_of_one_lt_of_neg hu (by linarith)
    rw [← he, norm_one] at hlt
    exact lt_irrefl _ hlt
  have h := (multipliable_one_add_of_summable hh).hasProd.inv₀
    (tprod_one_add_ne_zero_of_summable hne hh)
  simpa only [← sub_eq_add_neg] using h.multipliable

theorem regroup_D {s : ℂ} (f : FinitePlaceD → ℂ)
    (hf : ∀ U, ‖f U‖ = (U.asIdeal.absNorm : ℝ)^(-s.re)) (hs : 1 < s.re)
    (g : Nat.Primes → ℂ) (hg : ∀ p : Nat.Primes, ∏ U ∈ above p, (1 - f U) = g p)
    {z : ℂ} (hz : HasProd (fun p => (g p)⁻¹) z) :
    HasProd (fun U : FinitePlaceD => (1 - f U)⁻¹) z := by
  rw [← (Equiv.sigmaFiberEquiv below).hasProd_iff]
  refine hz.sigma_of_hasProd ?_ ((Equiv.sigmaFiberEquiv below).multipliable_iff.mpr
    (multipliable_inv_D hs f hf))
  intro p
  let _ : Fintype {v : FinitePlaceD // below v = p} :=
    Fintype.ofFinset (above p) (mem_above p)
  rw [← hg p, ← Finset.prod_inv_distrib, Finset.prod_subtype (above p) (mem_above p)]
  exact hasProd_fintype _

end
end Level23.Artin.CubicInduction
