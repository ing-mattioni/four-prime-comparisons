module
public import Level23.Continuation

/-!
For the cubic field, multiplication by the Riemann zeta function provides
a meromorphic continuation. Comparing the residues at 1 gives the first
special value of the continued eta L-function in terms of field invariants.
-/

@[expose] public section

open Complex Filter Topology NumberField
namespace Level23
noncomputable section

/-- Continuation of the ideal-norm Dirichlet series, with the point value
at its pole inherited from Mathlib's total definition of riemannZeta. -/
def cubicZeta (s : ℂ) : ℂ := riemannZeta s * etaL s

/-- Completion in the normalization Γℝ(s) (√23 / (2π))^s Γ(s). -/
def completedCubicZeta (s : ℂ) : ℂ := completedRiemannZeta s * completedL s

theorem cubicZeta_eq {s : ℂ} (hs : 1 < s.re) :
    cubicZeta s = dedekindZeta CubicField.F s := by
  rw [cubicZeta, etaL_eq_series hs, dedekind_zeta_factorization hs]

theorem cubicZeta_regular {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ cubicZeta s :=
  (differentiableAt_riemannZeta hs).mul (etaL_entire s)

private lemma mero_of_entire {g : ℂ → ℂ} (h : Differentiable ℂ g) : Meromorphic g :=
  meromorphicOn_univ.mp (analyticOnNhd_univ_iff_differentiable.mpr h).meromorphicOn

private theorem completed_zeta_mero : Meromorphic completedRiemannZeta := by
  rw [show completedRiemannZeta = fun s ↦ completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)
    from funext completedRiemannZeta_eq]
  have h := mero_of_entire differentiable_completedZeta₀
  fun_prop

theorem cubicZeta_meromorphic : Meromorphic cubicZeta := by
  suffices h : Meromorphic riemannZeta from h.mul (mero_of_entire etaL_entire)
  intro x
  have hh := completed_zeta_mero.mul (mero_of_entire differentiable_Gammaℝ_inv)
  apply (hh x).congr
  have hn : ∀ᶠ z : ℂ in 𝓝[≠] x, z ≠ 0 := by
    by_cases hx : x = 0
    · subst x
      exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds hx).filter_mono nhdsWithin_le_nhds
  filter_upwards [hn] with z hz
  simp only [Pi.mul_apply, riemannZeta_def_of_ne_zero hz, div_eq_mul_inv]

theorem completedCubicZeta_meromorphic : Meromorphic completedCubicZeta :=
  completed_zeta_mero.mul (mero_of_entire completedL_entire)

theorem completedCubicZeta_eq {s : ℂ} (hs : 1 < s.re) :
    completedCubicZeta s = Gammaℝ s * levelScale ^ s * Gamma s *
      dedekindZeta CubicField.F s := by
  have hp : 0 < s.re := lt_trans zero_lt_one hs
  have hn : s ≠ 0 := by intro h; simp [h] at hp
  rw [completedCubicZeta, completedL_eq_series hs, dedekind_zeta_factorization hs,
    riemannZeta_def_of_ne_zero hn]
  unfold levelScale
  field_simp [Gammaℝ_ne_zero_of_re_pos hp]

theorem cubicZeta_reflection (s : ℂ) :
    completedCubicZeta (1 - s) = completedCubicZeta s := by
  rw [completedCubicZeta, completedCubicZeta, functional_equation, completedRiemannZeta_one_sub]

theorem cubicZeta_residue :
    Tendsto (fun s : ℂ ↦ (s - 1) * cubicZeta s) (𝓝[≠] 1) (𝓝 (etaL 1)) := by
  simpa only [one_mul, cubicZeta, mul_assoc] using riemannZeta_residue_one.mul
    ((etaL_entire.continuous.tendsto 1).mono_left nhdsWithin_le_nhds)

/-- Match the complex residue with the field's independently defined
class number formula, by restriction to the real interval (1,∞). -/
theorem etaL_one : etaL 1 = (dedekindZeta_residue CubicField.F : ℂ) := by
  have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_one] using
        (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x : ℂ) ≠ 1
      exact_mod_cast (show 1 < x from hx).ne'
  apply tendsto_nhds_unique _ (tendsto_sub_one_mul_dedekindZeta_nhdsGT CubicField.F)
  refine (cubicZeta_residue.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 1 < (x : ℂ).re := hx
  simp only [Function.comp_apply, cubicZeta_eq hx']

theorem etaL_one_ne_zero : etaL 1 ≠ 0 := by
  rw [etaL_one]
  exact ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero _)

end
end Level23
