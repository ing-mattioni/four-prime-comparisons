module
public import Level23.CellProjSeries

/-! The local zeta function for a union of closed points of uniform
degree times projective space is identified by its actual point counts. -/
@[expose] public section
open PowerSeries
namespace Level23.Projective
noncomputable section

/-- One closed point of degree `f`, with affine factor of size `a`. -/
def cell (a f k : ℕ) : ℕ := if f ∣ k then f * a^k else 0

def geometric (a f : ℕ) (hf : 0 < f) : ℂ⟦X⟧ :=
  rescale (a : ℂ) (expand f hf.ne' (mk 1))

theorem geometric_mul (a f : ℕ) (hf : 0 < f) :
    geometric a f hf * (1 - (C (a : ℂ) * X)^f) = 1 := by
  have h := congrArg (fun q : ℂ⟦X⟧ => rescale (a : ℂ) (expand f hf.ne' q))
    (mk_one_mul_one_sub_eq_one ℂ)
  simpa only [map_mul,map_sub,map_one,expand_X,map_pow,rescale_X,geometric] using h

theorem cell_derivative (a f : ℕ) (hf : 0 < f) :
    X * d⁄dX (logSeries (cell a f)) = (f : ℂ⟦X⟧) * (geometric a f hf - 1) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply]
    have he : constantCoeff (geometric a f hf) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply,geometric,coeff_rescale,coeff_expand,coeff_mk]
      simp
    simp [he]
  | succ n =>
    rw [show coeff (n+1) (X * d⁄dX (logSeries (cell a f))) = coeff n (d⁄dX (logSeries (cell a f))) from
        by simpa only [pow_one] using coeff_X_pow_mul (d⁄dX (logSeries (cell a f))) 1 n]
    rw [logSeries_derivative,coeff_natCast_mul,map_sub,geometric,coeff_rescale,coeff_expand]
    simp only [coeff_mk,Pi.one_apply,cell]
    split <;> simp

theorem scale_derivative (b : ℂ) (f : ℕ) (hf : 0 < f) :
    X * d⁄dX (1 - (C b * X)^f) = -(f : ℂ⟦X⟧) * (C b * X)^f := by
  rw [map_sub,derivative_one,derivative_pow,Derivation.leibniz,derivative_X,derivative_C,
    smul_eq_mul,smul_eq_mul,zero_sub]
  conv_rhs => rhs; rw [← Nat.sub_add_cancel hf,pow_succ]
  ring

theorem cell_denominator (a f : ℕ) (hf : 0 < f) :
    Denominator (cell a f) (1 - (C (a : ℂ) * X)^f) := by
  constructor
  · simp [hf.ne']
  · apply mul_left_cancel₀ (X_ne_zero (R := ℂ))
    rw [mul_add,← mul_assoc,cell_derivative a f hf,scale_derivative _ _ hf,mul_zero]
    linear_combination (f : ℂ⟦X⟧) * geometric_mul a f hf

theorem count_decomposition (p f g r k : ℕ) :
    count p f g r k = ∑ j ∈ Finset.range (r+1), g * cell (p^j) f k := by
  rw [count,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cell,← pow_mul,← pow_mul,mul_comm j k]
  split <;> simp [mul_assoc]

theorem denominator (p f g r : ℕ) (hf : 0 < f) :
    Denominator (count p f g r) (polynomial p f g r) := by
  have h := Denominator.prod (Finset.range (r+1)) _ _
    (fun j => (cell_denominator (p^j) f hf).pow g)
  rw [show count p f g r = _ from funext (count_decomposition p f g r)]
  change Denominator _ (Polynomial.coeToPowerSeries.ringHom (polynomial p f g r))
  rw [polynomial,map_prod]
  simpa only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_pow,Polynomial.coe_sub,
    Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C,Nat.cast_pow] using h

theorem zeta (p f g r : ℕ) (hf : 0 < f) :
    localZeta (count p f g r) * (polynomial p f g r : ℂ⟦X⟧) = 1 :=
  (denominator p f g r hf).zeta

end
end Level23.Projective
