module
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.LinearCombination
public import Level23.CellProjCount

/-! A logarithmic derivative test for a point-counting Euler factor. The
normalization is fixed by the constant term. All identities are formal. -/
@[expose] public section
open PowerSeries
namespace Level23.Projective
noncomputable section

/-- Only the values at positive extension degrees matter. -/
def logSeries (c : ℕ → ℕ) : ℂ⟦X⟧ := mk fun k => (c k : ℂ) / k

def localZeta (c : ℕ → ℕ) : ℂ⟦X⟧ := (exp ℂ).subst (logSeries c)

theorem logSeries_zero (c : ℕ → ℕ) : (logSeries c).constantCoeff = 0 := by
  simp [logSeries,← coeff_zero_eq_constantCoeff_apply]

theorem localZeta_congr {c d : ℕ → ℕ} (h : ∀ k, 0 < k → c k = d k) :
    localZeta c = localZeta d := by
  suffices hh : logSeries c = logSeries d by rw [localZeta,localZeta,hh]
  ext k
  cases k with
  | zero => simp [logSeries]
  | succ k => simp [logSeries,h _ (Nat.succ_pos k)]

theorem logSeries_derivative (c : ℕ → ℕ) (n : ℕ) :
    coeff n (d⁄dX (logSeries c)) = (c (n+1) : ℂ) := by
  rw [coeff_derivative,logSeries,coeff_mk,Nat.cast_add_one]
  exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.succ_ne_zero n))

structure Denominator (c : ℕ → ℕ) (D : ℂ⟦X⟧) : Prop where
  normalized : constantCoeff D = 1
  equation : d⁄dX (logSeries c) * D + d⁄dX D = 0

theorem Denominator.zeta {c : ℕ → ℕ} {D : ℂ⟦X⟧} (hd : Denominator c D) :
    localZeta c * D = 1 := by
  have : HasUniqueDiv ℂ := .of_module_rat ℂ
  have hs : HasSubst (logSeries c) := .of_constantCoeff_zero' (logSeries_zero c)
  apply derivative.ext
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,localZeta,derivative_subst hs,derivative_exp,
      derivative_one]
    linear_combination (exp ℂ).subst (logSeries c) * hd.equation
  · rw [map_mul,hd.normalized,mul_one,map_one,localZeta,constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero (by rw [← constantCoeff_eq,logSeries_zero c])]
    simp

theorem Denominator.one : Denominator (fun _ => 0) 1 := by
  constructor
  · exact map_one _
  · rw [mul_one,derivative_one,add_zero]
    ext n
    simp [logSeries_derivative]

theorem Denominator.mul {c d : ℕ → ℕ} {A B : ℂ⟦X⟧} (ha : Denominator c A)
    (hb : Denominator d B) : Denominator (fun n => c n + d n) (A * B) := by
  have he : d⁄dX (logSeries fun n => c n + d n) =
      d⁄dX (logSeries c) + d⁄dX (logSeries d) := by
    ext n
    simp only [map_add,logSeries_derivative,Nat.cast_add]
  constructor
  · rw [map_mul,ha.normalized,hb.normalized,one_mul]
  · rw [he,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination B * ha.equation + A * hb.equation

theorem Denominator.pow {c : ℕ → ℕ} {A : ℂ⟦X⟧} (ha : Denominator c A) (g : ℕ) :
    Denominator (fun n => g * c n) (A^g) := by
  induction g with
  | zero => simp only [zero_mul,pow_zero]; exact .one
  | succ g ih => simp only [Nat.succ_mul,pow_succ]; exact ih.mul ha

theorem Denominator.prod {ι : Type} (s : Finset ι) (c : ι → ℕ → ℕ) (D : ι → ℂ⟦X⟧)
    (h : ∀ i, Denominator (c i) (D i)) :
    Denominator (fun n => ∑ i ∈ s, c i n) (∏ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Finset.prod_empty]; exact .one
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

end
end Level23.Projective
