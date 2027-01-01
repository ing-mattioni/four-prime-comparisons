module
public import Level23.AdelicExpansion

/-! Additive characters at all rational frequencies on the adelic quotient. -/
@[expose] public section
open NumberField
open scoped ComplexConjugate
namespace Level23.Adelic
noncomputable section

def frequency (q : ℚ) : CircleA → ℂ :=
  Quotient.lift (fun x : A => additive 1 (πA (inj q * x))) (by
    intro a b hab
    obtain ⟨r,hr⟩ := QuotientAddGroup.eq.mp (Quotient.sound hab)
    change inj r = -a + b at hr
    apply congrArg (additive 1)
    apply QuotientAddGroup.eq.mpr
    refine ⟨q*r,?_⟩
    change inj (q*r) = -(inj q * a) + inj q * b
    rw [show inj (q*r) = inj q * inj r from map_mul (algebraMap ℚ A) _ _,hr,mul_add,mul_neg])

theorem frequency_apply (q : ℚ) (x : A) :
    frequency q (πA x) = additive 1 (πA (inj q * x)) := rfl

theorem frequency_cont (q : ℚ) : Continuous (frequency q) := by
  apply (QuotientAddGroup.isQuotientMap_mk principal).continuous_iff.mpr
  have hp : Continuous πA := QuotientAddGroup.continuous_mk
  exact (additive_continuous 1).comp (hp.comp (continuous_const.mul continuous_id))

theorem frequency_zero (a : CircleA) : frequency 0 a = 1 := by
  obtain ⟨x,_,rfl⟩ := integral_representative a
  have h := additive_real 1 0
  simp [embedReal] at h
  rw [frequency_apply,show inj 0 = 0 from map_zero (algebraMap ℚ A),zero_mul]
  exact h

theorem frequency_mul (q r : ℚ) (a : CircleA) :
    frequency (q+r) a = frequency q a * frequency r a := by
  obtain ⟨x,_,rfl⟩ := integral_representative a
  simp only [frequency_apply,inj,map_add,add_mul,additive_mul]

theorem norm_frequency (q : ℚ) (a : CircleA) : ‖frequency q a‖ = 1 := by
  obtain ⟨x,_,rfl⟩ := integral_representative a
  exact norm_additive _ _

theorem frequency_conj (q : ℚ) (a : CircleA) :
    frequency (-q) a = conj (frequency q a) := by
  have h : frequency q a * frequency (-q) a = 1 := by
    rw [← frequency_mul,add_neg_cancel,frequency_zero]
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h)
  rw [h,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_frequency]
  norm_num

end
end Level23.Adelic
