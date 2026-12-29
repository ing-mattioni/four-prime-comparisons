module
public import Level23.Products

@[expose] public section

/-!
# Weight-one Hecke operators with the level-23 character

We reuse the representatives and permutation lemma of @evnsnclr's weight-two
argument in `Eta`. The upper left entry supplies the character twist.
At the level prime only the finite representatives occur.
-/

open Filter UpperHalfPlane CongruenceSubgroup
open OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped MatrixGroups ModularForm Topology Manifold Pointwise

noncomputable section
namespace Level23

def heckeTwist (p : ℕ) (i : Option (Fin p)) : ℂ :=
  chi23 (heckeRep p i 0 0 : ZMod 23)

/-- Reduction of the upper left entry of Aᵢγ = δAⱼ modulo 23 gives
χ(Aᵢ)χ(γ) = χ(δ)χ(Aⱼ). Both χ(γ) and χ(δ) square to one. -/
private lemma twist_route {p : ℕ} {i j : Option (Fin p)} {γ δ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 23) (hδ : δ ∈ Gamma0 23)
    (he : heckeRep p i * (γ : MatZ) = (δ : MatZ) * heckeRep p j) :
    heckeTwist p i * chi23 (δ 0 0 : ZMod 23) = chi23 (γ 0 0 : ZMod 23) * heckeTwist p j := by
  have hc : heckeRep p j 1 0 = 0 := by cases j <;> simp [heckeRep]
  have h := congrArg (fun A : MatZ ↦ (A 0 0 : ZMod 23)) he
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hc, Int.cast_add, Int.cast_mul,
    Gamma0_mem.mp hγ, mul_zero, add_zero] at h
  have heq : heckeTwist p i * chi23 (γ 0 0 : ZMod 23) =
      chi23 (δ 0 0 : ZMod 23) * heckeTwist p j := by
    unfold heckeTwist
    rw [← chi23_mul, ← chi23_mul, h]
  linear_combination
    chi23 (δ 0 0 : ZMod 23) * chi23 (γ 0 0 : ZMod 23) * heq -
    heckeTwist p i * chi23 (δ 0 0 : ZMod 23) * chi_sq γ hγ +
    heckeTwist p j * chi23 (γ 0 0 : ZMod 23) * chi_sq δ hδ

def heckeOneTerm (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) : ℍ → ℂ :=
  heckeTwist p i • (fFun ∣[(1 : ℤ)] heckeR p hp i)

/-- The Hecke transform of the half-difference, including U at 23. -/
def TOne (p : ℕ) (hp : p.Prime) : ℍ → ℂ := by
  classical
  letI : Fintype (HeckeIndices p) := Fintype.ofFinite _
  exact ∑ i : HeckeIndices p, heckeOneTerm p hp i.val

private lemma oneTerm_route {p : ℕ} (hp : p.Prime) {i j : Option (Fin p)} {γ δ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 23) (hδ : δ ∈ Gamma0 23)
    (he : heckeRep p i * (γ : MatZ) = (δ : MatZ) * heckeRep p j) :
    heckeOneTerm p hp i ∣[(1 : ℤ)] γ = chi23 (γ 0 0 : ZMod 23) • heckeOneTerm p hp j := by
  have hr : heckeR p hp i * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Matrix.SpecialLinearGroup.mapGL ℝ δ * heckeR p hp j := by
    apply Units.ext
    have hm := congrArg (fun A : MatZ ↦ A.map (Int.castRingHom ℝ)) he
    simp only [Matrix.GeneralLinearGroup.coe_mul, heckeR_matrix,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [Matrix.map_mul, Matrix.map_mul] at hm
    exact hm
  have hslash : ((fFun ∣[(1 : ℤ)] heckeR p hp i) ∣[(1 : ℤ)] γ) =
      chi23 (δ 0 0 : ZMod 23) • (fFun ∣[(1 : ℤ)] heckeR p hp j) := by
    rw [ModularForm.SL_slash, ← SlashAction.slash_mul]
    change (fFun ∣[(1 : ℤ)] (heckeR p hp i * Matrix.SpecialLinearGroup.mapGL ℝ γ)) = _
    rw [hr, SlashAction.slash_mul]
    have h := ModularForm.SL_slash (f := fFun) (k := (1 : ℤ)) δ
    change (fFun ∣[(1 : ℤ)] δ) =
      (fFun ∣[(1 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ δ) at h
    rw [← h, fFun_slash_gamma0 δ hδ, ModularForm.smul_slash, UpperHalfPlane.σ,
      ite_eq_left (heckeR_pos p hp j)]
    rfl
  unfold heckeOneTerm
  rw [ModularForm.SL_smul_slash, hslash, smul_smul, smul_smul, twist_route hγ hδ he]

theorem TOne_slash (p : ℕ) (hp : p.Prime) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 23) :
    TOne p hp ∣[(1 : ℤ)] γ = chi23 (γ 0 0 : ZMod 23) • TOne p hp := by
  classical
  let : Fintype (HeckeIndices p) := Fintype.ofFinite _
  obtain ⟨σ, hσ⟩ := hecke_permutation p hp γ hγ
  unfold TOne
  rw [SlashAction.sum_slash, Finset.smul_sum]
  calc
    _ = ∑ i : HeckeIndices p, chi23 (γ 0 0 : ZMod 23) • heckeOneTerm p hp (σ i).val := by
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨δ, hδ, he⟩ := hσ i
      exact oneTerm_route hp hγ hδ he
    _ = _ := Equiv.sum_comp σ (fun i : HeckeIndices p ↦
      chi23 (γ 0 0 : ZMod 23) • heckeOneTerm p hp i.val)

theorem TOne_holo (p : ℕ) (hp : p.Prime) : MDiff (TOne p hp) := by
  unfold TOne
  apply MDifferentiable.sum
  intro i _
  exact (CuspForm.translate fCusp (heckeR p hp i.val)).holo'.const_smul (heckeTwist p i.val)

/-- Each rational translate vanishes at every cusp because the conjugated
group remains arithmetic. -/
theorem TOne_limit (p : ℕ) (hp : p.Prime) (γ : SL(2, ℤ)) :
    Tendsto (TOne p hp ∣[(1 : ℤ)] γ) atImInfty (𝓝 0) := by
  classical
  let : Fintype (HeckeIndices p) := Fintype.ofFinite _
  let : (OMA.S_mo_398280.level 23).IsArithmetic := by
    unfold OMA.S_mo_398280.level
    infer_instance
  unfold TOne
  rw [SlashAction.sum_slash, Finset.sum_fn,
    show (0 : ℂ) = ∑ _ : HeckeIndices p, (0 : ℂ) by simp]
  apply tendsto_finsetSum
  intro i _
  let : (ConjAct.toConjAct (heckeR p hp i.1)⁻¹ • (OMA.S_mo_398280.level 23)).IsArithmetic := by
    simpa only [heckeR, map_inv] using
      Subgroup.IsArithmetic.conj (OMA.S_mo_398280.level 23) (heckeQ p hp i.1)⁻¹
  have h := CuspFormClass.zero_at_infty_slash
    (CuspForm.translate fCusp (heckeR p hp i.1)) γ
  change Tendsto ((fFun ∣[(1 : ℤ)] heckeR p hp i.1) ∣[(1 : ℤ)] γ) atImInfty (𝓝 0) at h
  rw [heckeOneTerm, ModularForm.SL_smul_slash]
  simpa only [mul_zero] using! h.const_mul (heckeTwist p i.1)

private lemma oneTerm_some (p : ℕ) (hp : p.Prime) (b : Fin p) (z : ℍ) :
    heckeOneTerm p hp (some b) z = (p : ℂ)⁻¹ * fFun (heckeR p hp (some b) • z) := by
  rw [heckeOneTerm, Pi.smul_apply, ModularForm.slash_apply, UpperHalfPlane.σ,
    ite_eq_left (heckeR_pos p hp (some b))]
  simp [heckeTwist, UpperHalfPlane.denom, heckeR_matrix, heckeRep, chi23_one, mul_comm]

private lemma oneTerm_none (p : ℕ) (hp : p.Prime) (z : ℍ) :
    heckeOneTerm p hp none z = chi23 (p : ZMod 23) * fFun (heckeR p hp none • z) := by
  rw [heckeOneTerm, Pi.smul_apply, ModularForm.slash_apply, UpperHalfPlane.σ,
    ite_eq_left (heckeR_pos p hp none)]
  simp [heckeTwist, UpperHalfPlane.denom, heckeR_matrix, heckeRep]

theorem TOne_apply (p : ℕ) (hp : p.Prime) (z : ℍ) :
    TOne p hp z = (∑ b : Fin p, (p : ℂ)⁻¹ * fFun (heckeR p hp (some b) • z)) +
      chi23 (p : ZMod 23) * fFun (heckeR p hp none • z) := by
  classical
  let : Fintype (HeckeIndices p) := Fintype.ofFinite _
  unfold TOne
  rw [Finset.sum_apply]
  by_cases h : p = 23
  · let e : Fin p ≃ HeckeIndices p := Equiv.ofBijective
      (fun b ↦ ⟨some b, Or.inr rfl⟩) (by
        constructor
        · intro a b he
          exact Option.some.inj (congrArg Subtype.val he)
        · rintro ⟨i, hi⟩
          cases i with
          | none => simp [heckeAllowed, h] at hi
          | some b => exact ⟨b, rfl⟩)
    have hzero : chi23 (p : ZMod 23) = 0 := by
      rw [h, chi23, show chi23Val ((23 : ℕ) : ZMod 23) = 0 by decide, Int.cast_zero]
    rw [← Equiv.sum_comp e (fun i : HeckeIndices p ↦ heckeOneTerm p hp i.val z),
      hzero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro b _
    exact oneTerm_some p hp b z
  · let e : Option (Fin p) ≃ HeckeIndices p :=
      { toFun := fun i ↦ ⟨i, Or.inl h⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Equiv.sum_comp e (fun i : HeckeIndices p ↦ heckeOneTerm p hp i.val z),
      Fintype.sum_option]
    simp [e, oneTerm_none, oneTerm_some, add_comm]

end Level23
end
