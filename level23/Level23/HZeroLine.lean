module
public import Level23.HZeroArtin
public import Level23.PSConductor
public import Level23.CubicContinuation

/-! The GL₁ constituent. We use the idele class group of the rationals
and evaluate the character on the local embeddings. Invariant proper
flags would require a dimension strictly between zero and one. -/
@[expose] public section
open NumberField Complex Polynomial Filter Topology
open scoped Classical
namespace Level23.Reciprocity
noncomputable section
open Adelic Adelic.Principal

abbrev HeckeChar := IdeleClassGroup ℤ ℚ →ₜ* ℂ

local instance instPrimeHZeroLine (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

def atPrime (χ : HeckeChar) (v : Place) : (localRing v)ˣ →* ℂ where
  toFun t := χ (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (fromPadic v t))
  map_one' := by simp
  map_mul' t s := by simp

def atReal (χ : HeckeChar) (r : infinity.Completionˣ) :=
  χ (IdeleClassGroup.ofCompletion ℤ ℚ infinity r)

def heckeAction (χ : HeckeChar) : Representation ℂ Aˣ ℂ where
  toFun t := χ (QuotientGroup.mk t) • (1 : Module.End ℂ ℂ)
  map_one' := by simp
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    simp [mul_assoc,mul_left_comm]

theorem heckeSimple (χ : HeckeChar) : (heckeAction χ).IsIrreducible := by
  have : Nontrivial (Subrepresentation (heckeAction χ)) := by
    refine ⟨⊥,⊤,fun h => ?_⟩
    exact (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤) (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W h
  have h' : W.toSubmodule ≠ ⊥ := fun e => h (Subrepresentation.toSubmodule_injective e)
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h'
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro y _
  simpa [smul_eq_mul,h0] using W.toSubmodule.smul_mem (y / x) hx

/-- GL₁ cuspidality is vacuous. We record explicitly that there is
no subspace defining a proper nonzero step of a flag. -/
theorem no_flag (W : Submodule ℚ ℚ) : W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact Or.inl h
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact Or.inr (top_unique fun y _ => by
    simpa [smul_eq_mul,h0] using W.smul_mem (y / x) hx)

def OneAutomorphic (χ : HeckeChar) : Prop :=
  (∀ t, ‖χ t‖ = 1) ∧ (heckeAction χ).IsIrreducible ∧
  Continuous (fun p : Aˣ × ℂ => heckeAction χ p.1 p.2) ∧
  (∀ t z, ‖heckeAction χ t z‖ = ‖z‖) ∧
  (∀ q : (IdeleGroup.principalSubgroup ℤ ℚ), ∀ z, heckeAction χ q.val z = z) ∧
  (∀ W : Submodule ℚ ℚ, W = ⊥ ∨ W = ⊤)

theorem one_automorphic : OneAutomorphic 1 := by
  refine ⟨fun _ => norm_one,heckeSimple _,?_,?_,?_,no_flag⟩
  · simpa [heckeAction] using (continuous_snd : Continuous (fun p : Aˣ × ℂ => p.2))
  · simp [heckeAction]
  · simp [heckeAction]

/-- At conductor one with trivial real component, the infinite factor
is Γℝ(s). The finite polynomials are evaluated on the actual character. -/
def oneFactors (χ : HeckeChar) : Factors where
  poly p := charEuler (atPrime χ (Rat.HeightOneSpectrum.primesEquiv.symm p))
  scale := Gammaℝ

theorem one_units (v : Place) : trivialOnUnits (atPrime 1 v) := fun _ _ => rfl

theorem one_exponent (v : Place) : HasExponent (atPrime 1 v) 0 :=
  (exponent_zero _).mpr (one_units v)

theorem one_arch (r) : atReal 1 r = 1 := rfl

theorem one_poly (p) : (oneFactors 1).poly p = lineM.poly p := by
  rw [line_poly,oneFactors]
  simp [charEuler,trivialOnUnits,atPrime]

theorem completed_zeta_meromorphic : Meromorphic completedRiemannZeta := by
  rw [show completedRiemannZeta = fun s => completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)
    from funext completedRiemannZeta_eq]
  have h := entire_mero differentiable_completedZeta₀
  fun_prop

theorem zeta_meromorphic : Meromorphic riemannZeta := by
  intro x
  have hh := completed_zeta_meromorphic.mul (entire_mero differentiable_Gammaℝ_inv)
  apply (hh x).congr
  have hn : ∀ᶠ z : ℂ in 𝓝[≠] x, z ≠ 0 := by
    by_cases hx : x = 0
    · subst x
      exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds hx).filter_mono nhdsWithin_le_nhds
  filter_upwards [hn] with z hz
  simp only [Pi.mul_apply,riemannZeta_def_of_ne_zero hz,div_eq_mul_inv]

theorem line_continues : lineM.Continues riemannZeta completedRiemannZeta := by
  refine ⟨zeta_meromorphic,completed_zeta_meromorphic,?_,?_⟩
  · intro s hs
    rw [show lineM.localValue s = fun p : Nat.Primes => (1 - (p.val : ℂ)^(-s))⁻¹ by
      funext p; simp [Factors.localValue,line_poly]]
    exact riemannZeta_eulerProduct_hasProd hs
  · intro s hs
    have hp : 0 < s.re := lt_trans zero_lt_one hs
    have hn : s ≠ 0 := by intro h; simp [h] at hp
    rw [line_scale,riemannZeta_def_of_ne_zero hn,mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hp)]

theorem one_continues : (oneFactors 1).Continues riemannZeta completedRiemannZeta := by
  have e : oneFactors 1 = lineM := congrArg₂ Factors.mk (funext one_poly)
    (funext fun s => (line_scale s).symm)
  exact e.symm ▸ line_continues

end
end Level23.Reciprocity
