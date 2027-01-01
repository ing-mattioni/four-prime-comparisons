module
public import Level23.FamCuspHecke

/-!
# Cuspidality from the eigenvalue at two

At any cusp the two branches with denominator two contribute equal
signed half-constants. The remaining branch contributes a signed full
constant. A nonzero constant would force an even eigenvalue, impossible
for the eigenvalue −1. No choice of a list of cusp representatives is used.
-/
@[expose] public section
open CongruenceSubgroup Matrix UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Topology Manifold
namespace Level23.Artin.CubicFamily.Cusp
noncomputable section

variable {N : ℕ} {f : ℍ → ℂ}

theorem even_vanishing (hN : Odd N) (hs : Squarefree N) (hl : Law N f) (hT : MinusOne f)
    (γ : SL(2,ℤ)) (hc : Even (γ 1 0)) {w : ℂ}
    (hw : Tendsto (f ∣[(1:ℤ)] γ) atImInfty (𝓝 w)) : w = 0 := by
  obtain ⟨t,ht,hm⟩ := shift_parameter hN hs (γ 0 1) (γ 1 0) (γ 1 1)
  let r := lowerSymbol (N := N) γ t
  have hr : r = 1 ∨ r = -1 := by
    obtain ⟨δ,_,hδ,he,_⟩ := route_some hN γ hc t ht hm 0
    rw [show r = jacobiSym (δ 0 0) N from he.symm]
    exact signs δ hδ
  have hsome (j : Fin 2) : Tendsto ((f ∣[(1:ℤ)] H (some j)) ∣[(1:ℤ)] γ)
      atImInfty (𝓝 ((2:ℂ)⁻¹*(r*w))) := by
    obtain ⟨δ,s,hδ,he,heq⟩ := route_some hN γ hc t ht hm j
    rw [rearrange_some γ δ j s heq,hl δ hδ,he,ModularForm.SL_smul_slash]
    exact sl_shift_limit s (limit_some 0 (hw.const_mul (r:ℂ)))
  obtain ⟨δ,hδ,heq⟩ := route_none hN γ hc t hm
  let q := jacobiSym (δ 0 0) N
  have hq : q = 1 ∨ q = -1 := signs δ hδ
  have hnone : Tendsto ((f ∣[(1:ℤ)] H none) ∣[(1:ℤ)] γ) atImInfty (𝓝 (q*w)) := by
    rw [rearrange_none γ δ t heq,hl δ hδ,ModularForm.SL_smul_slash]
    exact limit_none (sl_shift_limit (-t) (hw.const_mul (q:ℂ)))
  have htend : Tendsto
      ((((f ∣[(1:ℤ)] H (some 0)) ∣[(1:ℤ)] γ) + ((f ∣[(1:ℤ)] H (some 1)) ∣[(1:ℤ)] γ)) +
        ((f ∣[(1:ℤ)] H none) ∣[(1:ℤ)] γ))
      atImInfty (𝓝 ((2:ℂ)⁻¹*(r*w)+(2:ℂ)⁻¹*(r*w)+q*w)) :=
    ((hsome 0).add (hsome 1)).add hnone
  unfold MinusOne at hT
  rw [← SlashAction.add_slash,← SlashAction.add_slash,hT,SlashAction.neg_slash] at htend
  have hx := tendsto_nhds_unique htend hw.neg
  have hn : (r:ℂ)+q+1 ≠ 0 := by
    rcases hr with h|h <;> rcases hq with e|e <;> norm_num [h,e]
  exact (mul_eq_zero.mp (show ((r:ℂ)+q+1)*w = 0 by linear_combination hx)).resolve_left hn

/-- An abstract weight-one criterion, independent of the family. -/
theorem all_cusps (hN : Odd N) (hs : Squarefree N) (hl : Law N f) (hf : MDiff f)
    (hT : MinusOne f) (hb : ∀ γ : SL(2,ℤ), IsBoundedAtImInfty (f ∣[(1:ℤ)] γ))
    (γ : SL(2,ℤ)) : IsZeroAtImInfty (f ∣[(1:ℤ)] γ) := by
  obtain ⟨δ,hc,he⟩ := even_representative hN hl γ
  obtain ⟨w,hw⟩ := has_limit hN.pos hl hf δ (hb δ)
  rw [← he,IsZeroAtImInfty,ZeroAtFilter,← even_vanishing hN hs hl hT δ hc hw]
  exact hw

theorem vanishes (m : Parameter) {a D : ℤ} (he : a ^ 2 * D = Δ m) (hs : Squarefree D)
    (hl : Law D.natAbs (theta m D))
    (hb : ∀ γ : SL(2,ℤ), IsBoundedAtImInfty (theta m D ∣[(1:ℤ)] γ))
    (γ : SL(2,ℤ)) : IsZeroAtImInfty (theta m D ∣[(1:ℤ)] γ) := by
  have := level_mod_eight m he
  exact all_cusps (Nat.odd_iff.mpr (by omega)) (Int.squarefree_natAbs.mpr hs) hl
    (theta_holomorphic m D) (minus_one m he) hb γ

end
end Level23.Artin.CubicFamily.Cusp
