module
public import Level23.PSCells

/-! The smooth normalized principal series and its distinguished section supported on B K₁. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSSection (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

namespace Param
variable (P : Param v)

/-- The normalized smooth induction from the upper triangular Borel,
with the action by right translation. -/
def smooth : Submodule ℂ (Mat v → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ ∀ b : Mat v, b 1 0 = 0 →
    ∀ g, f (b*g) = P.factor b * f g}
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    exact ⟨hf.comp₂ hg (· + ·),fun b hb x => by simp [h b hb,k b hb,mul_add]⟩
  zero_mem' := ⟨IsLocallyConstant.const _,by simp⟩
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    exact ⟨hf.comp (c * ·),fun b hb x => by simp [h b hb,mul_left_comm]⟩

theorem smooth_trans {f : Mat v → ℂ} (h : f ∈ P.smooth) (g : Mat v) :
    (fun x => f (x*g)) ∈ P.smooth := by
  refine ⟨h.1.comp_continuous (continuous_id.mul (continuous_const (y := g))),?_⟩
  intro b hb x
  dsimp only
  rw [mul_assoc,h.2 b hb]

def onCell (g : Mat v) : Prop := ∃ b : Mat v, b 1 0 = 0 ∧ b⁻¹*g ∈ levelP v

def standard (g : Mat v) : ℂ :=
  if h : onCell g then P.factor h.choose else 0

theorem standard_cell {b k : Mat v} (h : b 1 0 = 0) (hk : k ∈ levelP v) :
    P.standard (b*k) = P.factor b := by
  have hex : onCell (b*k) := ⟨b,h,by rwa [inv_mul_cancel_left]⟩
  rw [standard,dite_eq_left hex]
  obtain ⟨ha,he⟩ := hex.choose_spec
  have hm := (levelP v).mul_mem he ((levelP v).inv_mem hk)
  rw [← mul_assoc, mul_inv_cancel_right] at hm
  have hu := P.factor_level (tri_mul (tri_inv ha) h) hm
  have hf := P.factor_mul ha (tri_mul (tri_inv ha) h)
  rw [hu,mul_one,mul_inv_cancel_left] at hf
  exact hf.symm

theorem standard_one : P.standard 1 = 1 := by
  simpa only [one_mul,P.factor_one] using
    P.standard_cell (b := 1) (by simp) (levelP v).one_mem

theorem standard_right (g k : Mat v) (hk : k ∈ levelP v) :
    P.standard (g*k) = P.standard g := by
  by_cases h : onCell g
  · obtain ⟨b,hb,hm⟩ := h
    have he : g = b * (b⁻¹*g) := (mul_inv_cancel_left _ _).symm
    rw [he,mul_assoc,P.standard_cell hb ((levelP v).mul_mem hm hk),P.standard_cell hb hm]
  have hn : ¬ onCell (g*k) := by
    rintro ⟨b,hb,hm⟩
    exact h ⟨b,hb,by
      have hh := (levelP v).mul_mem hm ((levelP v).inv_mem hk)
      rwa [← mul_assoc,mul_inv_cancel_right] at hh⟩
  rw [standard,standard,dite_eq_right hn,dite_eq_right h]

theorem standard_left (b : Mat v) (hb : b 1 0 = 0) (g : Mat v) :
    P.standard (b*g) = P.factor b * P.standard g := by
  by_cases h : onCell g
  · obtain ⟨a,ha,hm⟩ := h
    have he : g = a * (a⁻¹*g) := (mul_inv_cancel_left _ _).symm
    rw [he,← mul_assoc,P.standard_cell (tri_mul hb ha) hm,P.standard_cell ha hm,
      P.factor_mul hb ha]
  have hn : ¬ onCell (b*g) := by
    rintro ⟨a,ha,hm⟩
    exact h ⟨b⁻¹*a,tri_mul (tri_inv hb) ha,by rw [mul_inv_rev,inv_inv,mul_assoc]; exact hm⟩
  rw [standard,standard,dite_eq_right hn,dite_eq_right h,mul_zero]

theorem standard_mem : P.standard ∈ P.smooth := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr ?_,P.standard_left⟩
  intro x
  have hc : Continuous (fun y : Mat v => x⁻¹*y) := continuous_const.mul continuous_id
  have hm : ∀ᶠ y in 𝓝 x, x⁻¹*y ∈ levelP v :=
    (levelP_open v).preimage hc |>.mem_nhds (by
      change x⁻¹*x ∈ levelP v
      rw [inv_mul_cancel]
      exact (levelP v).one_mem)
  filter_upwards [hm] with y hy
  simpa only [mul_inv_cancel_left] using P.standard_right x _ hy

end Param

end
end Level23.Adelic.Principal
