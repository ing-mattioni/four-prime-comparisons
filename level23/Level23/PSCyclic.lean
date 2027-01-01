module
public import Level23.PSCut
public import Level23.PSBall

/-! The distinguished section generates the full smooth normalized
induction, at every prime including the conductor prime. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

local instance sectionFact (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

namespace Param

variable {v : Place} (P : Param v)

theorem std_small (x : localRing v) (hx : ‖x‖ < 1) : P.standard (lower x) = 1 := by
  simpa only [one_mul,P.standard_one] using P.standard_right 1 _ (lower_levelP x hx)

theorem std_down (hv : v ≠ place23) (x : localRing v) (hx : ‖x‖ < 1) :
    P.standard (lower x * down v) = P.factor (down v) := by
  have ht : ‖x / (uniformizer v).val‖ ≤ 1 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (uniformizer v).ne_zero),one_mul,
      uniformizer_val,Padic.norm_p]
    simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).mp (by simpa using hx)
  have he : lower x * down v = down v * lower (x / (uniformizer v).val) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [down,lower,scale,Matrix.mul_apply,Fin.sum_univ_two,
      mul_div_cancel₀ _ (uniformizer v).ne_zero]
  rw [he,P.standard_cell (by simp [down,scale]) (compact_lowerP hv _ ht)]

theorem standard_generates (W : Submodule ℂ (Mat v → ℂ)) (hw : W ≤ P.smooth)
    (hs : ∀ f ∈ W, ∀ h : Mat v, (fun g => f (g*h)) ∈ W) (hu : P.standard ∈ W) :
    W = P.smooth := by
  have he : ∃ u ∈ W, (∀ x : localRing v, u (lower x) = if ‖x‖ < 1 then 1 else 0) ∧
      u (weylP v) = 0 := by
    by_cases hv : v = place23
    · subst v
      refine ⟨_,hu,?_,P.standard_weyl⟩
      intro x
      split
      · exact P.std_small _ ‹_›
      rename_i hx
      obtain ⟨b,k,hb,hk,he⟩ := upper_cell (lower x) (by simpa [lower] using le_of_not_gt hx)
      rw [he,P.standard_right _ _ hk,P.standard_left _ hb,P.standard_weyl,mul_zero]
    refine ⟨_,W.smul_mem (P.factor (down v) - P.factor (up v))⁻¹
      (W.sub_mem (hs _ hu (down v)) (W.smul_mem (P.factor (up v)) hu)),?_,?_⟩
    · intro x
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      split
      · rename_i hx
        rw [P.std_down hv x hx,P.std_small x hx,mul_one,inv_mul_cancel₀ P.gap]
      rename_i hx
      rw [P.std_large (lower x) (by simpa [lower] using le_of_not_gt hx),sub_self,mul_zero]
    · simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      rw [P.std_large (weylP v) (by simp [weylP]),sub_self,mul_zero]
  obtain ⟨u,hU,h0,hinf⟩ := he
  refine le_antisymm hw ?_
  intro f hf
  exact ball_cyclic v P.factor P.factor_ne W hs (fun _ h => (hw h).2)
    u hU h0 hinf f hf.1 hf.2

theorem standard_cyclic :
    Submodule.span ℂ (Set.range fun h : Mat v => fun g => P.standard (g*h)) = P.smooth := by
  let W := Submodule.span ℂ (Set.range fun h : Mat v => fun g => P.standard (g*h))
  apply P.standard_generates W
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact P.smooth_trans P.standard_mem g
  · intro f hf g
    unfold W at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h,rfl⟩ := hx
      exact Submodule.subset_span ⟨g*h,by funext y; simp [mul_assoc]⟩
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact W.add_mem hx hy
    | smul a x _ hx => exact W.smul_mem a hx
  · exact Submodule.subset_span ⟨1,by funext g; simp⟩

end Param
end
end Level23.Adelic.Principal
