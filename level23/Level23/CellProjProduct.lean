module
public import Level23.CellProjZeta

/-! A projective bundle identity at the level of point counts. No uniformity
of the base or rationality of its zeta series is required. -/
@[expose] public section
open PowerSeries
namespace Level23.Projective
noncomputable section

theorem localZeta_constant (c : ℕ → ℕ) : constantCoeff (localZeta c) = 1 := by
  rw [localZeta,constantCoeff_eq,
    constantCoeff_subst_of_constantCoeff_zero (by rw [← constantCoeff_eq,logSeries_zero c])]
  simp

theorem localZeta_diff (c : ℕ → ℕ) :
    d⁄dX (localZeta c) = localZeta c * d⁄dX (logSeries c) := by
  have hs : HasSubst (logSeries c) := .of_constantCoeff_zero' (logSeries_zero c)
  rw [localZeta,derivative_subst hs,derivative_exp]

theorem inverse_denominator (c : ℕ → ℕ) :
    Denominator c (localZeta c)⁻¹ := by
  constructor
  · rw [constantCoeff_inv,localZeta_constant,inv_one]
  · have h := PowerSeries.mul_inv_cancel (localZeta c) (by rw [localZeta_constant]; exact one_ne_zero)
    rw [derivative_inv',localZeta_diff]
    linear_combination -(localZeta c)⁻¹ * d⁄dX (logSeries c) * h

theorem rescale_diff (a : ℂ) (A : ℂ⟦X⟧) :
    d⁄dX (rescale a A) = C a * rescale a (d⁄dX A) := by
  ext n
  rw [coeff_derivative,coeff_C_mul,coeff_rescale,coeff_rescale,coeff_derivative,pow_succ]
  ring

theorem cell_denominator_of_base {c : ℕ → ℕ} {D : ℂ⟦X⟧} (hd : Denominator c D)
    (a : ℕ) : Denominator (fun k => c k * a^k) (rescale (a : ℂ) D) := by
  have h : logSeries (fun k => c k * a^k) = rescale (a : ℂ) (logSeries c) := by
    ext n
    rw [logSeries,logSeries,coeff_rescale,coeff_mk,coeff_mk,Nat.cast_mul,Nat.cast_pow]
    ring
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply,hd.normalized]
  · rw [h,rescale_diff,rescale_diff,mul_assoc,← map_mul,← mul_add,← map_add,hd.equation,
      map_zero,mul_zero]

theorem zeta_from_cells {ι : Type} (s : Finset ι) (c : ℕ → ℕ) (size : ι → ℕ) :
    localZeta (fun k => ∑ i ∈ s, c k * size i ^ k) =
      ∏ i ∈ s, rescale (size i : ℂ) (localZeta c) := by
  let D := fun i => rescale (size i : ℂ) (localZeta c)⁻¹
  have h := Denominator.prod s _ D (fun i => cell_denominator_of_base (inverse_denominator c) (size i))
  have h1 : (∏ i ∈ s, rescale (size i : ℂ) (localZeta c)) * (∏ i ∈ s, D i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [show D i = _ from rfl,← map_mul,(inverse_denominator c).zeta,map_one]
  exact mul_right_cancel₀ (right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)) (h.zeta.trans h1.symm)

theorem zeta_projective (p r : ℕ) (c : ℕ → ℕ) :
    localZeta (fun k => c k * ∑ j ∈ Finset.range (r+1), (p^k)^j) =
      ∏ j ∈ Finset.range (r+1), rescale ((p:ℂ)^j) (localZeta c) := by
  have h := zeta_from_cells (Finset.range (r+1)) c (fun j => p^j)
  simp only [Nat.cast_pow] at h
  rw [← h]
  refine localZeta_congr fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← pow_mul,← pow_mul,mul_comm j k]

/-- An arbitrary sequence of finite point sets, for example those of a
variety over successive finite extensions. Only `k > 0` is used. -/
theorem zeta_arbitrary (A K : ℕ → Type) [∀ k, Finite (A k)]
    [∀ k, Field (K k)] [∀ k, Finite (K k)] (p r : ℕ)
    (h : ∀ k, 0 < k → Nat.card (K k) = p^k) :
    localZeta (fun k => Nat.card (A k × points (K k) r)) =
      ∏ j ∈ Finset.range (r+1), rescale ((p : ℂ)^j) (localZeta (fun k => Nat.card (A k))) := by
  rw [← zeta_projective]
  exact localZeta_congr fun k hk => by rw [Nat.card_prod,card_points,h k hk]

end
end Level23.Projective
