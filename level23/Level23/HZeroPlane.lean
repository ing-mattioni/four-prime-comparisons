module
public import Level23.HZeroArtin
public import Level23.PSAllPrimes
public import Level23.PSConductor
public import Level23.HardyCorrespondence

/-! The GL₂ factors are read from the principal series and the two
real parity characters. The two orderings are allowed at every finite
place. The conductor is checked directly by its valuations. -/
@[expose] public section
open NumberField Complex
open scoped ComplexConjugate Classical
namespace Level23.Reciprocity
noncomputable section
open Adelic Adelic.Principal Adelic.Automorphic

local instance instPrimeHZeroPlane (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

abbrev Family := ∀ v, Param v

def twoFactors (P : Family) (σ : Place → Bool) : Factors where
  poly p :=
    let v := Rat.HeightOneSpectrum.primesEquiv.symm p
    (P v).inducingEuler (σ v)
  scale s := (23 : ℂ) ^ (s / 2) * WReal.archGamma s

variable (P : Family) (σ : Place → Bool)

theorem two_poly (A : Models) (p) : (twoFactors P σ).poly p = (planeM A).poly p := by
  rw [plane_poly,twoFactors]
  simp only [Param.inducingEuler_eta,prime,Equiv.apply_symm_apply]

theorem two_scale (A : Models) (s) : (twoFactors P σ).scale s = (planeM A).scale s := by
  simp [twoFactors,planeM,scaleOf,WReal.archGamma_eq,Gammaℝ_mul_Gammaℝ_add_one]

theorem two_conductor (v : Place) :
    ∃ i j : ℕ, HasExponent ((P v).ordered (σ v)).1 i ∧
      HasExponent ((P v).ordered (σ v)).2 j ∧
      i + j = Nat.factorization 23 (prime v) := by
  obtain ⟨i,j,hi,hj,hij⟩ := (P v).conductor_exponents (σ v)
  refine ⟨i,j,hi,hj,?_⟩
  rw [hij, (by decide : Nat.Prime 23).factorization]
  by_cases hv : v = place23
  · simp [hv,prime23]
  have hn : prime v ≠ 23 := fun h => hv (Rat.HeightOneSpectrum.primesEquiv.injective
    (Subtype.ext (h.trans prime23.symm)))
  simp [hv,Ne.symm hn]

/-- Every choice of the local models gives the same conductor integer. -/
theorem two_conductor_unique {N : ℕ} (hN : N ≠ 0)
    (h : ∀ v : Place, ∃ i j : ℕ, HasExponent ((P v).ordered (σ v)).1 i ∧
      HasExponent ((P v).ordered (σ v)).2 j ∧ i + j = N.factorization (prime v)) :
    N = 23 := by
  apply Nat.factorization_inj hN (by decide)
  ext p
  by_cases hp : p.Prime
  · let v : Place := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
    have e : prime v = p := congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply ⟨p,hp⟩)
    obtain ⟨a,b,ha,hb,hab⟩ := h v
    obtain ⟨i,j,hi,hj,hij⟩ := two_conductor P σ v
    rw [e] at hab hij
    exact hab.symm.trans ((congrArg₂ Nat.add (ha.unique hi) (hb.unique hj)).trans hij)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem real_match (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    ∃ (c : Artin.Absolute) (hc : ∀ x, ι (c x) = conj (ι x))
      (U : Artin.V ≃ₗ[ℂ] Artin.V), ∀ w x,
      Artin.absoluteRho (WReal.lift c (WReal.square_conjugation ι hc) w) (U x) =
        U (WReal.parameter w x) ∧
      infinityAction (componentMap w) (extremal x) = extremal (WReal.parameter w x) ∧
      WReal.parameter w (WReal.parityBasis x) =
        WReal.parityBasis (fun i => (WReal.sign w)^WReal.exponent i * x i) := by
  obtain ⟨c,hc,_⟩ := Artin.absolute_complex_place ι
  exact ⟨c,hc,real_parameter_matching ι hc⟩

theorem two_continues : (twoFactors P σ).Continues etaL (fun s => 2 * completedL s) := by
  refine ⟨entire_mero etaL_entire,entire_mero Artin.completed_entire,?_,?_⟩
  · intro s hs
    have h := inducing_product P σ hs
    rw [Classical.quotient hs] at h
    exact h
  · intro s hs
    change 2 * completedL s = (23 : ℂ) ^ (s / 2) * WReal.archGamma s * etaL s
    rw [Classical.scale,WReal.archGamma_normalization,completedL_eq_series hs,etaL_eq_series hs]
    unfold levelScale
    ring

theorem plane_equality (A : Models) :
    (planeM A).ordinary ⟨_,_,plane_continues A⟩ =
      (twoFactors P σ).ordinary ⟨_,_,two_continues P σ⟩ ∧
    (planeM A).completed ⟨_,_,plane_continues A⟩ =
      (twoFactors P σ).completed ⟨_,_,two_continues P σ⟩ :=
  (planeM A).compare _ _ (fun p => (two_poly P σ A p).symm)
    (fun s => (two_scale P σ A s).symm)

end
end Level23.Reciprocity
