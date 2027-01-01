module
public import Level23.PSBallPartition

/-! A section supported on the open unit ball generates all compactly
supported locally constant chart sections by right translation. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Metric
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

variable {v : Place}
local instance genFact (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

private theorem scale_ball (a x : localRing v) (t : (localRing v)ˣ) :
    lower x * (lower (-a) * scale t⁻¹ 1) = scale t⁻¹ 1 * lower ((x-a)/t.val) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower,scale,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv,sub_eq_add_neg,add_mul]

private theorem at_infinity (a : localRing v) (t : (localRing v)ˣ) :
    (weylP v * (lower (-a) * scale t⁻¹ 1) * weylP v) 1 0 = 0 := by
  simp [weylP,lower,scale,Matrix.mul_apply,Fin.sum_univ_two]

variable (χ : G (localRing v) → ℂ)
  (hχ : ∀ b : G (localRing v), b 1 0 = 0 → χ b ≠ 0)
  (W : Submodule ℂ (G (localRing v) → ℂ))
  (hs : ∀ f ∈ W, ∀ h : G (localRing v), (fun g => f (g*h)) ∈ W)
  (hb : ∀ f ∈ W, ∀ b : G (localRing v), b 1 0 = 0 → ∀ g, f (b*g) = χ b * f g)
  (u : G (localRing v) → ℂ) (hu : u ∈ W)
  (h0 : ∀ x : localRing v, u (lower x) = if ‖x‖ < 1 then 1 else 0)
  (hw : u (weylP v) = 0)

include hχ hs hb hu h0 hw

theorem ball_piece (a : localRing v) (t : (localRing v)ˣ) (z : ℂ) :
    ∃ F ∈ W, F (weylP v) = 0 ∧
      ∀ x, F (lower x) = if x ∈ ball a ‖t.val‖ then z else 0 := by
  let g := lower (-a) * scale t⁻¹ 1
  let b := scale t⁻¹ 1
  have hb0 : b 1 0 = 0 := by simp [b,scale]
  refine ⟨_,W.smul_mem (z / χ b) (hs u hu g),?_,?_⟩
  · have hl := hb u hu _ (at_infinity a t) (weylP v)
    rw [mul_assoc _ (weylP v),weylP_mul_self,mul_one,hw,mul_zero] at hl
    change z / χ b * u (weylP v * g) = 0
    rw [hl,mul_zero]
  · intro x
    change z / χ b * u (lower x * g) = _
    unfold g
    rw [scale_ball,hb u hu _ hb0,h0,← mul_assoc,div_mul_cancel₀ _ (hχ _ hb0)]
    simp only [norm_div,div_lt_iff₀ (norm_pos_iff.mpr t.ne_zero),one_mul,mem_ball,dist_eq_norm]
    split <;> simp

theorem chart_piece (S : Set (localRing v)) (hc : IsCompact S) (ho : IsOpen S)
    (F : localRing v → ℂ) (hf : IsLocallyConstant F) :
    ∃ H ∈ W, H (weylP v) = 0 ∧ ∀ x, H (lower x) = if x ∈ S then F x else 0 := by
  obtain ⟨r,s,hcvr,he,hd⟩ := chart_partition S hc ho F hf
  choose L hL hLw hLx using
    (fun a : S => ball_piece χ hχ W hs hb u hu h0 hw a.val (r a) (F a.val))
  refine ⟨∑ a ∈ s, L a,W.sum_mem (fun a _ => hL a),?_,?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun a _ => hLw a
  intro x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    obtain ⟨a,ha,ha'⟩ := Set.mem_iUnion₂.mp (hcvr hx)
    rw [Finset.sum_eq_single_of_mem a ha,hLx,ite_eq_left ha']
    · exact (he _ _ ha').2.symm
    intro b hb' hba
    rw [hLx,ite_eq_right]
    exact fun hh => Set.disjoint_left.mp (hd b hb' a ha hba) hh ha'
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro a _
    rw [hLx,ite_eq_right]
    exact fun hh => hx (he _ _ hh).1

end
end Level23.Adelic.Principal
