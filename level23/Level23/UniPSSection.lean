module
public import Level23.UniPSParam
public import Level23.UniCellLevel

/-! The normalized distinguished section and its full fixed line, including ramified p. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Principal (Mat diag_ne tri_mul tri_inv tri_diag evalChar evalChar_mul evalChar_coe
  avgK avg_conj avg_add avg_smul avg_pos avg_nonneg avg_invariant integral_cell up down big_chart
  ball_cyclic finite_cells)

local instance factUniPSSection (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place} [Spec v]

namespace Param
variable (P : Param v)

def factor (b : Mat v) : ℂ :=
  evalChar P.first (b 0 0) * evalChar P.second (b 1 1) *
    ((Real.sqrt ‖b 0 0‖ : ℂ) / (Real.sqrt ‖b 1 1‖ : ℂ))

theorem factor_mul {b c : Mat v} (h : b 1 0 = 0) (k : c 1 0 = 0) :
    P.factor (b*c) = P.factor b * P.factor c := by
  rw [factor,factor,factor,tri_diag h k,tri_diag h k,
    evalChar_mul _ (diag_ne h).1 (diag_ne k).1,evalChar_mul _ (diag_ne h).2 (diag_ne k).2,
    norm_mul,norm_mul,Real.sqrt_mul (norm_nonneg _),Real.sqrt_mul (norm_nonneg _),
    Complex.ofReal_mul,Complex.ofReal_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem factor_scale (x y : (localRing v)ˣ) :
    P.factor (scale x y) = P.first x * P.second y *
    ((Real.sqrt ‖x.val‖ : ℂ) / (Real.sqrt ‖y.val‖ : ℂ)) := by
  simp [factor,scale]

theorem factor_one : P.factor 1 = 1 := by
  rw [← map_one (scalar2 : (localRing v)ˣ →* Mat v), scalar2_scaleP, factor_scale]
  simp

theorem factor_ne (b : Mat v) (h : b 1 0 = 0) : P.factor b ≠ 0 := by
  have he := P.factor_mul h (tri_inv h)
  rw [mul_inv_cancel,factor_one] at he
  exact left_ne_zero_of_mul_eq_one he.symm

theorem factor_sq {b : Mat v} (h : b 1 0 = 0) :
    conj (P.factor b) * P.factor b = (‖b 0 0‖ : ℂ) / (‖b 1 1‖ : ℂ) := by
  have hn : ‖P.factor b‖ = Real.sqrt ‖b 0 0‖ / Real.sqrt ‖b 1 1‖ := by
    rw [factor,evalChar,evalChar,dite_eq_left (diag_ne h).1,dite_eq_left (diag_ne h).2,
      norm_mul,norm_mul,P.first_norm,P.second_norm,one_mul,one_mul,norm_div,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn,div_pow,
    Real.sq_sqrt (norm_nonneg _),Real.sq_sqrt (norm_nonneg _),Complex.ofReal_div]

theorem factor_scalar (t : (localRing v)ˣ) :
    P.factor (scalar2 t) = centre v t := by
  have hn := (Real.sqrt_pos.mpr (norm_pos_iff.mpr t.ne_zero)).ne'
  rw [scalar2_scaleP,factor_scale,div_self (Complex.ofReal_ne_zero.mpr hn),mul_one,P.central]

end Param

theorem level_diag {b : Mat v} (h : b 1 0 = 0) (k : b ∈ levelP v) (i : Fin 2) :
    ‖b i i‖ = 1 := by
  obtain ⟨hb,hc⟩ := (levelP_iff v b).mp k
  refine le_antisymm (hb.1 i i) ?_
  have he := tri_diag h (tri_inv h) i
  rw [mul_inv_cancel,show (1 : Mat v) i i = 1 by simp] at he
  calc
    1 = ‖b i i * b⁻¹ i i‖ := by rw [← he,norm_one]
    _ ≤ ‖b i i‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hc.1 i i)

theorem Param.factor_level (P : Param v) {b : Mat v}
    (h : b 1 0 = 0) (k : b ∈ levelP v) : P.factor b = 1 := by
  have ha := level_diag h k 0
  have hd := level_diag h k 1
  have hs : P.second (Units.mk0 _ (diag_ne h).2) = 1 := by
    by_cases hv : bad v
    · exact P.second_small _ (((levelP_iff _ _).mp k).1.2 hv).2
    exact P.second_unit hv _ hd
  rw [factor,evalChar,evalChar,dite_eq_left (diag_ne h).1,dite_eq_left (diag_ne h).2,
    P.first_unit _ ha,hs,ha,hd]
  simp

theorem lower_cell (g : Mat v) (h : ‖g 1 0‖ < ‖g 1 1‖) :
    ∃ (b k : Mat v), b 1 0 = 0 ∧ k ∈ levelP v ∧ g = b*k := by
  have hd := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  let x := g 1 0 / g 1 1
  have hx : ‖x‖ < 1 := by
    rw [show x = g 1 0 / g 1 1 from rfl,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hd)).mpr h
  refine ⟨g * (lower x)⁻¹,lower x,?_,lower_levelP x hx,(inv_mul_cancel_right _ _).symm⟩
  rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
  simp [lower,x,mul_div_cancel₀ _ hd]

theorem upper_cell (g : Mat v) (h : ‖g 1 1‖ ≤ ‖g 1 0‖) :
    ∃ (b k : Mat v), b 1 0 = 0 ∧ k ∈ levelP v ∧ g = b * weylP v * k := by
  have hc : g 1 0 ≠ 0 := by
    intro hz
    exact (diag_ne hz).2 (norm_le_zero_iff.mp (by simpa [hz] using h))
  let x := g 1 1 / g 1 0
  have hx : ‖x‖ ≤ 1 := by
    unfold x
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hc)).mpr h
  refine ⟨g * (upper x)⁻¹ * weylP v,upper x,?_,upper_levelP x hx,?_⟩
  · rw [weylP_right,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simp [upper,x,mul_div_cancel₀ _ hc]
  rw [mul_assoc _ (weylP v) (weylP v),weylP_mul_self,mul_one,inv_mul_cancel_right]

namespace Param
variable (P : Param v)

/-- The normalized smooth induction from the upper triangular Borel,
with the action by right translation. -/
abbrev smooth := Principal.sections P.first P.second

theorem smooth_trans {f : Mat v → ℂ} (h : f ∈ P.smooth) (g : Mat v) :
    (fun x => f (x*g)) ∈ P.smooth := Principal.sections_trans _ _ h g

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

theorem weyl_zero (hv : bad v) (f : Mat v → ℂ) (hm : f ∈ P.smooth)
    (hk : ∀ g k, k ∈ levelP v → f (g*k) = f g) : f (weylP v) = 0 := by
  obtain ⟨t,ht,he⟩ := Spec.ω_bad (v := v) hv
  have hw := hk (weylP v) (scale t 1) (scale_levelP _ ht)
  rw [weylP_scale,hm.2 _ (by simp [scale])] at hw
  change P.factor (scale 1 t) * f (weylP v) = _ at hw
  rw [P.factor_scale,(P.ramified hv).2] at hw
  simp [centre,ht,he] at hw
  exact CharZero.neg_eq_self_iff.mp hw

theorem standard_weyl (hv : bad v) : P.standard (weylP v) = 0 :=
  P.weyl_zero hv _ P.standard_mem P.standard_right

theorem fixed_unique (f : Mat v → ℂ) (hm : f ∈ P.smooth)
    (hk : ∀ g k, k ∈ levelP v → f (g*k) = f g) (g : Mat v) :
    f g = f 1 * P.standard g := by
  rcases lt_or_ge ‖g 1 0‖ ‖g 1 1‖ with h|h
  · obtain ⟨b,k,hb,hk',rfl⟩ := lower_cell g h
    rw [P.standard_cell hb hk',hm.2 b hb,show f k = f 1 by simpa using hk 1 k hk',mul_comm]
    rfl
  obtain ⟨b,k,hb,hk',rfl⟩ := upper_cell g h
  rw [hk _ _ hk',P.standard_right _ _ hk',hm.2 b hb,P.standard_left b hb]
  by_cases hv : bad v
  · rw [P.weyl_zero hv _ hm hk,P.standard_weyl hv,mul_zero,mul_zero,mul_zero]
  have hw := weyl_good hv
  rw [show f (weylP v) = f 1 by simpa using hk 1 _ hw,
    show P.standard (weylP v) = 1 by simpa [P.standard_one] using P.standard_right 1 _ hw,
    mul_one,mul_comm]
  rfl

end Param
end
end Level23.Adelic.Uniform
