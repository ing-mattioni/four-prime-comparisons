module
public import Level23.PSChar

/-! Normalized Borel multiplier and its modulus squared. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factBorel (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

abbrev Mat (w : Place) := G (localRing w)

theorem diag_ne {b : Mat v} (h : b 1 0 = 0) : b 0 0 ≠ 0 ∧ b 1 1 ≠ 0 := by
  have he := b.det.ne_zero
  rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,h,mul_zero,sub_zero] at he
  exact mul_ne_zero_iff.mp he

theorem tri_mul {b c : Mat v} (h : b 1 0 = 0) (k : c 1 0 = 0) :
    (b*c) 1 0 = 0 := by simp [Matrix.mul_apply,Fin.sum_univ_two,h,k]

theorem tri_inv {b : Mat v} (h : b 1 0 = 0) : b⁻¹ 1 0 = 0 := by
  have he := congrArg (fun m : Mat v => m 1 0) (mul_inv_cancel b)
  change (b*b⁻¹) 1 0 = (1 : Mat v) 1 0 at he
  rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two] at he
  rw [h,zero_mul,zero_add,show (1 : Mat v) 1 0 = 0 by simp] at he
  exact (mul_eq_zero.mp he).resolve_left (diag_ne h).2

theorem tri_diag {b c : Mat v} (h : b 1 0 = 0) (k : c 1 0 = 0) (i : Fin 2) :
    (b*c) i i = b i i * c i i := by
  fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,h,k]

def evalChar (χ : (localRing v)ˣ →* ℂ) (x : localRing v) : ℂ :=
  if h : x ≠ 0 then χ (Units.mk0 x h) else 0

@[simp] theorem evalChar_coe (χ : (localRing v)ˣ →* ℂ) (x : (localRing v)ˣ) :
    evalChar χ x.val = χ x := by rw [evalChar,dite_eq_left x.ne_zero]; exact congrArg χ (Units.ext rfl)

theorem evalChar_mul (χ : (localRing v)ˣ →* ℂ) {a b : localRing v} (ha : a ≠ 0) (hb : b ≠ 0) :
    evalChar χ (a*b) = evalChar χ a * evalChar χ b := by
  exact (evalChar_coe χ (Units.mk0 a ha * Units.mk0 b hb)).trans
    ((map_mul χ _ _).trans (congrArg₂ (· * ·) (evalChar_coe χ (Units.mk0 a ha)).symm
      (evalChar_coe χ (Units.mk0 b hb)).symm))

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
    P.factor (scalar2 t) = omegaP v (fromPadic v t) := by
  have hn := (Real.sqrt_pos.mpr (norm_pos_iff.mpr t.ne_zero)).ne'
  rw [scalar2_scaleP,factor_scale,div_self (Complex.ofReal_ne_zero.mpr hn),mul_one,P.central]

end Param

end
end Level23.Adelic.Principal
