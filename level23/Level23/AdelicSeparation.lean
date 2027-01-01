module
public import Level23.AdelicExpansion

/-! Rational dilation on ℚ ∖ 𝔸 and separation by rational frequencies. -/

@[expose] public section
open NumberField Topology Filter
open scoped Real
namespace Level23.Adelic
noncomputable section

def rationalDilation (q : ℚ) : CircleA → CircleA :=
  Quotient.lift (fun x : A => πA (inj q * x)) (by
    intro x y h
    obtain ⟨r,hr⟩ := QuotientAddGroup.eq.mp (Quotient.sound h)
    change inj r = -x + y at hr
    apply QuotientAddGroup.eq.mpr
    refine ⟨q*r, ?_⟩
    change inj (q*r) = -(inj q * x) + inj q * y
    rw [show inj (q*r) = inj q * inj r from map_mul (algebraMap ℚ A) _ _,hr,mul_add,mul_neg])

theorem rationalDilation_cont (q : ℚ) : Continuous (rationalDilation q) :=
  (QuotientAddGroup.isQuotientMap_mk principal).continuous_iff.mpr
    (QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id))

theorem rationalDilation_cancel (p q : ℚ) (hpq : p*q = 1) :
    Function.LeftInverse (rationalDilation p) (rationalDilation q) := by
  intro a
  obtain ⟨x,_,rfl⟩ := integral_representative a
  change πA (inj p * (inj q * x)) = πA x
  rw [← mul_assoc,← map_mul,hpq,map_one,one_mul]

/-- Every nonzero rational acts by an additive automorphism of the adelic circle. -/
def scaleA (q : ℚˣ) : CircleA ≃ₜ+ CircleA where
  toFun := rationalDilation q.val
  invFun := rationalDilation q.inv
  left_inv := rationalDilation_cancel _ _ q.inv_val
  right_inv := rationalDilation_cancel _ _ q.val_inv
  map_add' a b := by
    obtain ⟨x,_,rfl⟩ := integral_representative a
    obtain ⟨y,_,rfl⟩ := integral_representative b
    rw [← map_add]
    change πA (inj q.val * (x+y)) = πA (inj q.val * x) + πA (inj q.val * y)
    rw [mul_add,map_add]
  continuous_toFun := rationalDilation_cont _
  continuous_invFun := rationalDilation_cont _

theorem scale_apply (q : ℚˣ) (x : A) :
    scaleA q (πA x) = πA (inj (q : ℚ) * x) := rfl

theorem scaled_real (q : ℚˣ) (t : ℝ) :
    scaleA q (πA (embedReal t)) = πA (embedReal ((q : ℚ) * t)) := by
  rw [scale_apply]
  congr 1
  apply Prod.ext
  · change (inj q.val).1 * realInverse t = realInverse _
    rw [← real_arch (inj q.val), arch_inj, map_mul]
  · exact mul_zero _

theorem arch_integer_of_additive {x : A} (hx : x.2 ∈ integers)
    (h : additive 1 (πA x) = 1) : ∃ k : ℤ, archRing x = (k : ℝ) := by
  rw [additive_integral 1 hx,Int.cast_one,mul_one,Complex.exp_eq_one_iff] at h
  obtain ⟨k,hk⟩ := h
  rw [mul_comm (k : ℂ)] at hk
  have hp : (2 * π * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact ⟨k,by exact_mod_cast mul_left_cancel₀ hp hk⟩

theorem zero_arch_representative (a : CircleA) (h : additive 1 a = 1) :
    ∃ x : A, x.2 ∈ integers ∧ archRing x = 0 ∧ πA x = a := by
  obtain ⟨y,hy,rfl⟩ := integral_representative a
  obtain ⟨k,hk⟩ := arch_integer_of_additive hy h
  refine ⟨y - inj k,?_,?_,?_⟩
  · change y.2 - qf (k : ℚ) ∈ integers
    rw [map_intCast]
    exact integers.sub_mem hy (intCast_mem _ _)
  · rw [map_sub,arch_inj,Rat.cast_intCast,hk,sub_self]
  · rw [map_sub,show πA (inj k) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ⟨k,rfl⟩,sub_zero]

theorem integral_of_zero_arch {x : A} (hx : archRing x = 0)
    (h : additive 1 (πA x) = 1) : x.2 ∈ integers := by
  obtain ⟨y,hy,hy',he⟩ := zero_arch_representative _ h
  obtain ⟨r,hr⟩ := QuotientAddGroup.eq.mp he
  change inj r = -y + x at hr
  have H := congrArg archRing hr
  rw [arch_inj,map_add,map_neg,hx,hy',neg_zero,zero_add] at H
  have hr0 : r = 0 := by exact_mod_cast H
  rw [hr0,show inj 0 = 0 from map_zero (algebraMap ℚ A)] at hr
  have hxy : x = y := by simpa using congrArg (y + ·) hr.symm
  exact hxy.symm ▸ hy

/-- Divisibility by all factorials in the profinite integers forces zero. -/
theorem finite_zero_of_divisible (u : F)
    (hu : ∀ n : ℕ, qf (n.factorial : ℚ)⁻¹ * u ∈ integers) : u = 0 := by
  apply RestrictedProduct.ext
  intro v
  have H : ‖pv v u‖ ≤ 0 := by
    refine ge_of_tendsto (factorial_small v) (Eventually.of_forall fun n => ?_)
    have h := (integral_iff _).mp (hu n) v
    have hn : (n.factorial : ℚ) ≠ 0 := by positivity
    have he : pv v u = (n.factorial : localRing v) * pv v (qf (n.factorial : ℚ)⁻¹ * u) := by
      rw [← map_natCast (pv v),← map_mul,← mul_assoc,← map_natCast qf,← map_mul,
        mul_inv_cancel₀ hn,map_one,one_mul]
    rw [he,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h
  have hz : pv v u = 0 := norm_le_zero_iff.mp H
  apply (pad v).injective
  change pv v u = (pad v) 0
  rw [map_zero,hz]

theorem trivial_scaled (a : CircleA)
    (h : ∀ q : ℚˣ, additive 1 (scaleA q a) = 1) : a = 0 := by
  have h1 : scaleA 1 a = a := by
    obtain ⟨x,_,rfl⟩ := integral_representative a
    rw [scale_apply,Units.val_one,show inj 1 = 1 from map_one (algebraMap ℚ A),one_mul]
  obtain ⟨x,_,hx,rfl⟩ := zero_arch_representative a (h1 ▸ h 1)
  have hf : x.2 = 0 := by
    apply finite_zero_of_divisible
    intro n
    let q := Units.mk0 (n.factorial : ℚ)⁻¹ (by positivity)
    have hq := h q
    rw [scale_apply] at hq
    exact integral_of_zero_arch (by rw [map_mul,hx,mul_zero]) hq
  have ha : x.1 = 0 := by rw [← real_arch x,hx,map_zero]
  rw [show x = 0 from Prod.ext ha hf,map_zero]

/-- Every distinct pair of adelic classes is distinguished by a rational frequency. -/
theorem scaled_separates {a b : CircleA} (h : a ≠ b) :
    ∃ q : ℚˣ, additive 1 (scaleA q a) ≠ additive 1 (scaleA q b) := by
  by_contra! h'
  apply h
  apply sub_eq_zero.mp
  apply trivial_scaled
  intro q
  have hn : additive 1 (scaleA q b) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_additive]
    exact one_ne_zero
  apply mul_right_cancel₀ hn
  rw [← additive_mul,← map_add,sub_add_cancel,h' q,one_mul]

end
end Level23.Adelic
