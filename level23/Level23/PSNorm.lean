module
public import Level23.PSFixed
public import Level23.PSMeasure

/-! The maximal compact norm on the entire space of locally constant sections. -/
@[expose] public section
open NumberField IsDedekindDomain UniformSpace
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSNorm (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

theorem level_integral {k : Mat v} (h : k ∈ levelP v) : integralP v k :=
  ⟨((levelP_iff _ _).mp h).1.1,((levelP_iff _ _).mp h).2.1⟩

theorem integral_cell (x : Mat v) :
    ∃ b k : Mat v, b 1 0 = 0 ∧ integralP v k ∧ x = b*k := by
  rcases lt_or_ge ‖x 1 0‖ ‖x 1 1‖ with h|h
  · obtain ⟨b,k,hb,hk,rfl⟩ := lower_cell x h
    exact ⟨b,k,hb,level_integral hk,rfl⟩
  obtain ⟨b,k,hb,hk,rfl⟩ := upper_cell x h
  have hw : weylP v ∈ ints v := by
    change integralP v (weylP v)
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [weylP]
  exact ⟨b,weylP v * k,hb,(ints v).mul_mem hw (level_integral hk),mul_assoc _ _ _⟩

namespace Param
variable (P : Param v)

def translate (g : Mat v) : P.smooth →ₗ[ℂ] P.smooth where
  toFun f := ⟨fun x => f.val (x*g), P.smooth_trans f.property g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_apply (g x : Mat v) (f : P.smooth) :
    (P.translate g f).val x = f.val (x*g) := rfl

@[simp] theorem translate_one (f : P.smooth) : P.translate 1 f = f := by
  ext x
  rw [translate_apply,mul_one]

@[simp] theorem translate_mul (g h : Mat v) (f : P.smooth) :
    P.translate (g*h) f = P.translate g (P.translate h f) := by
  ext x
  rw [translate_apply,translate_apply,translate_apply,mul_assoc]

def pair (f h : P.smooth) : ℂ := avgK v (fun k => conj (f.val k) * h.val k)

theorem pair_conj (f h : P.smooth) : conj (P.pair h f) = P.pair f h := by
  rw [pair,← avg_conj,pair]
  simp only [map_mul,starRingEnd_self_apply,mul_comm]

theorem pair_add (f h w : P.smooth) : P.pair (f+h) w = P.pair f w + P.pair h w := by
  unfold pair
  simp only [Submodule.coe_add,Pi.add_apply,map_add,add_mul]
  exact avg_add _ _ _ (f.property.1.continuous.star.mul w.property.1.continuous)
    (h.property.1.continuous.star.mul w.property.1.continuous)

theorem pair_smul (f h : P.smooth) (a : ℂ) : P.pair (a • f) h = conj a * P.pair f h := by
  unfold pair
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    map_mul,mul_assoc]
  exact avg_smul _ _ _

theorem pair_pos (f : P.smooth) (h : f ≠ 0) : 0 < (P.pair f f).re := by
  obtain ⟨x,hx⟩ : ∃ x, f.val x ≠ 0 := by
    by_contra! hh
    exact h (Subtype.ext (funext hh))
  obtain ⟨b,k,hb,hk,rfl⟩ := integral_cell x
  rw [f.property.2 b hb] at hx
  exact avg_pos v _ f.property.1.continuous k hk (right_ne_zero_of_mul hx)

theorem pair_density (f h : P.smooth) (b : Mat v) (hb : b 1 0 = 0) (g : Mat v) :
    conj (f.val (b*g)) * h.val (b*g) =
      (‖b 0 0‖ : ℂ) / (‖b 1 1‖ : ℂ) * (conj (f.val g) * h.val g) := by
  rw [f.property.2 b hb,h.property.2 b hb,map_mul,← P.factor_sq hb]
  ring

end Param

end
end Level23.Adelic.Principal
