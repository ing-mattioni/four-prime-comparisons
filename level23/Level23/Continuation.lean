module
public import Level23.FunctionalEquation

/-!
The unique entire continuation of the eta Dirichlet series. We remove
the gamma factor using its entire reciprocal, including at the nonpositive
integers. The reverse identity with Γ is stated only away from its poles.
-/

@[expose] public section

open Complex Filter Topology
namespace Level23
noncomputable section

def levelScale : ℂ := ↑(Real.sqrt 23) / (2 * ↑Real.pi)

theorem levelScale_ne_zero : levelScale ≠ 0 := by
  unfold levelScale
  exact div_ne_zero (ofReal_ne_zero.mpr (by positivity))
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))

theorem levelScale_pow_ne_zero (s : ℂ) : levelScale ^ s ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl levelScale_ne_zero)

/-- The globally defined L-function, obtained from the entire completion. -/
def etaL (s : ℂ) : ℂ := completedL s * (levelScale ^ s)⁻¹ * (Gamma s)⁻¹

theorem etaL_entire : Differentiable ℂ etaL := by
  have h : Differentiable ℂ (fun s : ℂ ↦ levelScale ^ s) :=
    differentiable_id.const_cpow (.inl levelScale_ne_zero)
  exact (completedL_entire.mul (h.inv levelScale_pow_ne_zero)).mul differentiable_one_div_Gamma

theorem etaL_eq_series {s : ℂ} (hs : 1 < s.re) :
    etaL s = LSeries (fun n ↦ (e n : ℂ)) s := by
  have h := Gamma_ne_zero_of_re_pos (lt_trans zero_lt_one hs)
  rw [etaL, completedL_eq_series hs]
  change levelScale ^ s * Gamma s * _ * (levelScale ^ s)⁻¹ * (Gamma s)⁻¹ = _
  field_simp [levelScale_pow_ne_zero s]

theorem etaL_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (e n : ℂ)) s (etaL s) := by
  rw [etaL_eq_series hs]
  exact (eta_LSeriesSummable hs).LSeriesHasSum

theorem etaL_eq_fromRoots {s : ℂ} (hs : 1 < s.re) :
    etaL s = LSeries (fun n ↦ (fromRoots n : ℂ)) s := by
  simp_rw [fromRoots_eq]
  exact etaL_eq_series hs

/-- Entire continuation is unique by the identity theorem, applied near 2. -/
theorem etaL_unique (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → g s = LSeries (fun n ↦ (e n : ℂ)) s) : g = etaL := by
  apply (analyticOnNhd_univ_iff_differentiable.mpr hg).eq_of_eventuallyEq
    (analyticOnNhd_univ_iff_differentiable.mpr etaL_entire) (z₀ := 2)
  filter_upwards [continuous_re.continuousAt.eventually
    (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with s hs
  exact (he s hs).trans (etaL_eq_series hs).symm

theorem completedL_eq_gamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    completedL s = levelScale ^ s * Gamma s * etaL s := by
  rw [etaL]
  field_simp [levelScale_pow_ne_zero s, Gamma_ne_zero hs]

theorem etaL_trivial_zero (n : ℕ) : etaL (-(n : ℂ)) = 0 := by
  simp [etaL, Gamma_neg_nat_eq_zero]

/-- Reflection written in terms of the continued L-function at regular
arguments of both gamma factors. The completed version has no exceptions. -/
theorem etaL_reflection {s : ℂ} (h : ∀ n : ℕ, s ≠ -(n : ℂ))
    (h' : ∀ n : ℕ, 1 - s ≠ -(n : ℂ)) :
    levelScale ^ (1 - s) * Gamma (1 - s) * etaL (1 - s) =
      levelScale ^ s * Gamma s * etaL s := by
  rw [← completedL_eq_gamma h, ← completedL_eq_gamma h', functional_equation]

end
end Level23
