module
public import Level23.PSBallPiece
public import Level23.PSBallChart

/-! A section supported on the open unit ball generates the entire smooth
principal series. The two disjoint compact charts cover the Borel quotient. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Metric
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

local instance ballFact (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

theorem ball_cyclic (v : Place) (χ : G (localRing v) → ℂ)
    (hχ : ∀ b : G (localRing v), b 1 0 = 0 → χ b ≠ 0)
    (W : Submodule ℂ (G (localRing v) → ℂ))
    (hs : ∀ f ∈ W, ∀ h : G (localRing v), (fun g => f (g*h)) ∈ W)
    (hb : ∀ f ∈ W, ∀ b : G (localRing v), b 1 0 = 0 → ∀ g, f (b*g) = χ b * f g)
    (u : G (localRing v) → ℂ) (hu : u ∈ W)
    (h0 : ∀ x : localRing v, u (lower x) = if ‖x‖ < 1 then 1 else 0)
    (hw : u (weylP v) = 0) (f : G (localRing v) → ℂ) (hf : IsLocallyConstant f)
    (ht : ∀ b : G (localRing v), b 1 0 = 0 → ∀ g, f (b*g) = χ b * f g) : f ∈ W := by
  obtain ⟨L,hL,hLw,hLx⟩ := chart_piece χ hχ W hs hb u hu h0 hw
    (closedBall 0 1) (isCompact_closedBall _ _) (IsUltrametricDist.isOpen_closedBall _ one_ne_zero)
    _ (hf.comp_continuous (chart_lower_cont v))
  have hc : IsCompact (ball (0 : localRing v) 1) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (IsUltrametricDist.isClosed_ball _ _) ball_subset_closedBall
  obtain ⟨R,hR,hRw,hRx⟩ := chart_piece χ hχ W hs hb u hu h0 hw
    (ball 0 1) hc isOpen_ball _ (hf.comp_continuous
      ((chart_lower_cont v).mul (continuous_const (y := weylP v))))
  simp only [Function.comp_apply,mem_closedBall,mem_ball,dist_zero_right] at hLx hRx
  let H := L + (fun g => R (g * weylP v))
  have hH : H ∈ W := W.add_mem hL (hs R hR _)
  have he : f = H := by
    funext g
    obtain ⟨b,x,hb0,hx⟩ := compact_charts g
    rcases hx with ⟨hx,rfl⟩ | ⟨hx,rfl⟩
    · have hR0 : R (lower x * weylP v) = 0 := by
        apply chart_vanish χ R (hb _ hR) hRw
        intro hn
        rw [hRx,ite_eq_right]
        exact not_lt.mpr (by rw [norm_inv,one_le_inv₀ (norm_pos_iff.mpr hn)]; exact hx)
      rw [ht _ hb0,hb _ hH _ hb0]
      change _ = _ * (L (lower x) + R (lower x * weylP v))
      rw [hR0,add_zero,hLx,ite_eq_left hx]
    · have hL0 : L (lower x * weylP v) = 0 := by
        apply chart_vanish χ L (hb _ hL) hLw
        intro hn
        rw [hLx,ite_eq_right]
        exact not_le.mpr (by rw [norm_inv,one_lt_inv₀ (norm_pos_iff.mpr hn)]; exact hx)
      rw [ht _ hb0,hb _ hH _ hb0]
      change _ = _ * (L (lower x * weylP v) + R (lower x * weylP v * weylP v))
      rw [hL0,zero_add,mul_assoc,weylP_mul_self,mul_one,hRx,ite_eq_left hx]
      rfl
  rwa [he]

end
end Level23.Adelic.Principal
