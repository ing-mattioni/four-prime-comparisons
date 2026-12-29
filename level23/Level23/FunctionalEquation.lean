module
public import Level23.Fricke
public import Level23.ProfileDecay
public import Level23.MellinSeries

/-!
Mellin completion at level 23. The inversion on the imaginary axis gives a
self-dual strong functional equation pair of weight one and root number +1.
-/

@[expose] public section

open Complex Filter Topology
namespace Level23
noncomputable section

def etaPair : WeakFEPair ℂ where
  f := profile
  g := profile
  k := 1
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := profile_integrable
  hg_int := profile_integrable
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq t ht := by simpa only [one_mul, Real.rpow_one, smul_eq_mul] using profile_inv t ht
  hf_top r := by simpa only [sub_zero] using profile_decay r
  hg_top r := by simpa only [sub_zero] using profile_decay r

theorem etaPair_strong : IsStrongFEPair etaPair := ⟨rfl, rfl⟩

theorem profile_decay_zero (r : ℝ) :
    profile =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ r) := etaPair_strong.hf_zero r

/-- The completion is the Mellin integral itself on the whole plane. -/
def completedL : ℂ → ℂ := mellin profile

theorem completedL_hasMellin (s : ℂ) : HasMellin profile s (completedL s) := by
  have h := etaPair_strong.hasMellin s
  rw [etaPair_strong.Λ_eq] at h
  exact h

theorem completedL_entire : Differentiable ℂ completedL := by
  have h := etaPair_strong.differentiable_Λ
  rw [etaPair_strong.Λ_eq] at h
  exact h

/-- The reflection is valid at every complex argument, including 0 and 1. -/
theorem functional_equation (s : ℂ) : completedL (1 - s) = completedL s := by
  have h := etaPair.functional_equation s
  rw [etaPair_strong.Λ_eq, etaPair_strong.symm_Λ_eq] at h
  change completedL (↑(1 : ℝ) - s) = (1 : ℂ) • completedL s at h
  simpa only [ofReal_one, one_smul] using h

/-- Link to the original Dirichlet series, with the exact level factor. -/
theorem completedL_eq_series {s : ℂ} (hs : 1 < s.re) :
    completedL s = (↑(Real.sqrt 23) / (2 * ↑Real.pi) : ℂ) ^ s *
      Gamma s * LSeries (fun n ↦ (e n : ℂ)) s :=
  profile_mellin_eq hs

end
end Level23
