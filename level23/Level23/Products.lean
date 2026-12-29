module
public import Level23.Theta
public import Level23.Eta

@[expose] public section

/-!
# Products of the two weight-one series at level 23

At the zero coset the Weil transformation is scalar on Γ₀(23).
Both series have the same quadratic character, which cancels in
the product. The difference vanishes at every cusp, so both products
are cusp forms even though the second theta series has constant term one.

This argument uses @chenyangsu's theta transformations and @evnsnclr's
space of weight-two cusp forms, adapted in the imported modules.
-/

open Filter UpperHalfPlane CongruenceSubgroup
open OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped MatrixGroups ModularForm Topology Manifold

noncomputable section
namespace Level23

lemma chi_sq (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 23) :
    chi23 (γ 0 0 : ZMod 23) * chi23 (γ 0 0 : ZMod 23) = 1 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  have hcast := congrArg (fun x : ℤ ↦ (x : ZMod 23)) hdet
  push_cast at hcast
  rw [Gamma0_mem.mp hγ, mul_zero, sub_zero] at hcast
  have ha := left_ne_zero_of_mul_eq_one hcast
  rw [← chi23_mul]
  have hsq : ∀ x : ZMod 23, x ≠ 0 → chi23Val (x * x) = 1 := by decide
  simp [chi23, hsq _ ha]

lemma row_sum (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 23)
    (F : ZMod 23 → ℍ → ℂ) :
    ∑ s : ZMod 23, weilRep (mod23 γ) 0 s • F s =
      chi23 (γ 0 0 : ZMod 23) • F 0 := by
  have hc : mod23 γ 1 0 = 0 := Gamma0_mem.mp hγ
  have row (s : ZMod 23) : weilRep (mod23 γ) 0 s =
      if s = 0 then chi23 (γ 0 0 : ZMod 23) else 0 := by
    change weilMat (mod23 γ) 0 s = if s = 0 then chi23 (mod23 γ 0 0) else 0
    simp [weilMat, hc, e23_zero]
  rw [Finset.sum_eq_single 0]
  · simp [row]
  · intro s _ hs
    simp [row, hs]
  · simp

theorem fFun_slash_gamma0 (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 23) :
    fFun ∣[(1 : ℤ)] γ = chi23 (γ 0 0 : ZMod 23) • fFun := by
  rw [fFun_slash, row_sum γ hγ (fun s ↦ Θ1 s - Θ2 s)]
  exact smul_comm (1 / 2 : ℂ) (chi23 (γ 0 0 : ZMod 23)) (Θ1 0 - Θ2 0)

theorem theta2_slash_gamma0 (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 23) :
    Θ2 0 ∣[(1 : ℤ)] γ = chi23 (γ 0 0 : ZMod 23) • Θ2 0 := by
  rw [Θ2_transform, row_sum γ hγ Θ2]

lemma fFun_limit (γ : SL(2, ℤ)) :
    Tendsto (fFun ∣[(1 : ℤ)] γ) atImInfty (𝓝 0) := by
  let : (OMA.S_mo_398280.level 23).IsArithmetic := by
    unfold OMA.S_mo_398280.level
    infer_instance
  exact CuspFormClass.zero_at_infty_slash fCusp γ

lemma theta2_limit (γ : SL(2, ℤ)) :
    ∃ c : ℂ, Tendsto (Θ2 0 ∣[(1 : ℤ)] γ) atImInfty (𝓝 c) := by
  rw [Θ2_transform]
  have h := tendsto_finsetSum (Finset.univ : Finset (ZMod 23)) fun s _ ↦
    (tendsto_Θ2_atImInfty s).const_mul (weilRep (mod23 γ) 0 s)
  refine ⟨∑ s : ZMod 23, weilRep (mod23 γ) 0 s * (if s = 0 then (1 : ℂ) else 0), ?_⟩
  have hfn : (∑ s : ZMod 23, weilRep (mod23 γ) 0 s • Θ2 s) =
      fun z : ℍ ↦ ∑ s : ZMod 23, weilRep (mod23 γ) 0 s * Θ2 s z := by
    ext z
    simp [Finset.sum_apply]
  rw [hfn]
  exact h

def productForm (g : ℍ → ℂ)
    (hslash : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 23 →
      g ∣[(1 : ℤ)] γ = chi23 (γ 0 0 : ZMod 23) • g)
    (hholo : MDiff g)
    (hlim : ∀ γ : SL(2, ℤ), ∃ c : ℂ, Tendsto (g ∣[(1 : ℤ)] γ) atImInfty (𝓝 c)) :
    S23 where
  toFun := fFun * g
  slash_action_eq' A hA := by
    rcases hA with ⟨γ, hγ, rfl⟩
    change (fFun * g) ∣[(1 : ℤ) + 1] γ = fFun * g
    rw [ModularForm.mul_slash_SL2, fFun_slash_gamma0 γ hγ, hslash γ hγ]
    funext z
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, chi_sq γ hγ, one_mul]
  holo' := by
    have hf : MDiff fFun := fCusp.holo'
    exact hf.mul hholo
  zero_at_cusps' {c} hc := by
    have hle : G0 ≤ 𝒮ℒ := fun A ⟨γ, _, hγ⟩ ↦ ⟨γ, hγ⟩
    have hc' : IsCusp c 𝒮ℒ := hc.mono hle
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    intro γ _
    obtain ⟨d, hd⟩ := hlim γ
    change Tendsto ((fFun * g) ∣[(1 : ℤ) + 1] γ) atImInfty (𝓝 0)
    rw [ModularForm.mul_slash_SL2]
    have h := (fFun_limit γ).mul hd
    rw [zero_mul] at h
    exact h

/-- The square of the half-difference of the two theta series. -/
def square : S23 :=
  productForm fFun fFun_slash_gamma0 fCusp.holo' (fun γ ↦ ⟨0, fFun_limit γ⟩)

/-- The half-difference times the theta series of 2x² + xy + 3y². -/
def mixed : S23 :=
  productForm (Θ2 0) theta2_slash_gamma0 (mdifferentiable_Θ2 0) theta2_limit

theorem coe_square : (square : ℍ → ℂ) = fFun * fFun := rfl
theorem coe_mixed : (mixed : ℍ → ℂ) = fFun * Θ2 0 := rfl

end Level23
end
