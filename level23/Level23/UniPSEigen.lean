module
public import Level23.UniPSAction
public import Level23.UniCellShift
public import Level23.UniCellSum

/-! Hecke eigenvector and normalized matrix coefficient of the principal series. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Principal (Mat diag_ne tri_mul tri_inv tri_diag evalChar evalChar_mul evalChar_coe
  avgK avg_conj avg_add avg_smul avg_pos avg_nonneg avg_invariant integral_cell up down big_chart
  ball_cyclic finite_cells)

local instance factUniPSEigen (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place} [Spec v]

open Orbit (sqrtP sqrtP_sq)

namespace Param
variable (P : Param v)

def heckeSection (g : Mat v) := ∑ i : Ixp v, P.standard (g * primeShift v i)

theorem heckeSection_mem : P.heckeSection ∈ P.smooth := by
  have h : (∑ i : Ixp v, (fun g => P.standard (g * primeShift v i))) ∈ P.smooth :=
    P.smooth.sum_mem (fun i _ => P.smooth_trans P.standard_mem _)
  convert h using 1
  funext g
  rw [heckeSection,Finset.sum_apply]

theorem heckeSection_right (g k : Mat v) (hk : k ∈ levelP v) :
    P.heckeSection (g*k) = P.heckeSection g := by
  obtain ⟨σ,hσ⟩ := shift_perm k hk
  unfold heckeSection
  rw [← Equiv.sum_comp σ (fun i => P.standard (g * primeShift v i))]
  apply Finset.sum_congr rfl
  intro i _
  have h := P.standard_right (g * primeShift v (σ i)) _ (hσ i)
  rwa [mul_assoc,mul_inv_cancel_left,← mul_assoc] at h

theorem hecke_upper (i : Fin (prime v)) :
    P.standard (primeShift v (upIndex v i)) = P.first (uniformizer v) / sqrtP v := by
  have hb : (upper (-(i.val : localRing v))) 1 0 = 0 := by simp [upper]
  have hu : P.factor (upper (-(i.val : localRing v))) = 1 := by
    simp [factor,upper,evalChar]
  rw [prime_up,P.standard_left _ hb,hu,one_mul,
    ← mul_one (scale (uniformizer v) 1),P.standard_cell (by simp [scale]) (levelP v).one_mem]
  simp [factor_scale,sqrtP,uniformizer_val,Padic.norm_p,Real.sqrt_inv,div_eq_mul_inv]

theorem hecke_lower (h : ¬bad v ∨ (none : Option (Fin (prime v))).isSome) :
    P.standard (primeShift v ⟨none,h⟩) = P.second (uniformizer v) * sqrtP v := by
  rw [prime_down,← mul_one (scale 1 (uniformizer v)),
    P.standard_cell (by simp [scale]) (levelP v).one_mem]
  simp [factor_scale,sqrtP,uniformizer_val,Padic.norm_p,Real.sqrt_inv]

theorem heckeSection_one : P.heckeSection 1 =
    (Real.sqrt (prime v) : ℂ) * eigen v := by
  simp only [heckeSection,one_mul]
  rw [split_sum _ _ (P.first (uniformizer v) / sqrtP v)
    (P.second (uniformizer v) * sqrtP v) P.hecke_upper P.hecke_lower,← P.trace]
  change ((prime v : ℂ) * _ + _) = sqrtP v * _
  have hn : sqrtP v ≠ 0 := by
    intro he
    have hh := sqrtP_sq v
    rw [he,zero_pow (by decide)] at hh
    exact (Nat.cast_ne_zero.mpr (Orbit.hpv v).ne_zero) hh.symm
  rw [← sqrtP_sq]
  split <;> field_simp
  ring

theorem hecke (g : Mat v) :
    ∑ i : Ixp v, P.standard (g * primeShift v i) =
      (Real.sqrt (prime v) : ℂ) * eigen v * P.standard g := by
  change P.heckeSection g = _
  rw [P.fixed_unique _ P.heckeSection_mem P.heckeSection_right,P.heckeSection_one]

theorem translate_scalar (t : (localRing v)ˣ) (f : P.smooth) :
    P.translate (scalar2 t) f = centre v t • f := by
  ext g
  rw [translate_apply,scalar2,← Matrix.GeneralLinearGroup.scalar_commute]
  change f.val (scalar2 t * g) = centre v t * f.val g
  rw [f.property.2 _ (by rw [scalar2_scaleP]; simp [scale])]
  change P.factor (scalar2 t) * f.val g = _
  rw [P.factor_scalar]

theorem act_center (r : (localRing v)ˣ) (x : P.H) :
    P.π (scalar2 (r)) x = centre v r • x := by
  refine P.dense.induction_on x (isClosed_eq (P.π _).continuous
    (continuous_const_smul _ : Continuous (fun y : P.H => centre v r • y))) ?_
  intro f
  rw [π_embed,translate_scalar,map_smul]

theorem sum_translate :
    ∑ i : Ixp v, P.translate (primeShift v i) P.seed =
      ((Real.sqrt (prime v) : ℂ) * eigen v) • P.seed := by
  ext x
  rw [Submodule.coe_sum,Finset.sum_apply]
  exact P.hecke x

theorem eigenvector :
    ∑ i : Ixp v, P.π (primeShift v i) P.unit =
      ((Real.sqrt (prime v) : ℂ) * eigen v) • P.unit := by
  simp_rw [act_unit]
  rw [← Finset.smul_sum,← map_sum,P.sum_translate,map_smul,unit,vector,smul_comm]

def coeff (g : Mat v) : ℂ := inner ℂ P.unit (P.π g P.unit)

theorem coeff_one : P.coeff 1 = 1 := by
  rw [coeff,map_one]
  change inner ℂ P.unit P.unit = _
  rw [inner_self_eq_norm_sq_to_K,P.norm_unit]
  simp

theorem coeff_inv (g : Mat v) : P.coeff g⁻¹ = conj (P.coeff g) := by
  rw [coeff,coeff,inner_conj_symm,← (P.π g).inner_map_map P.unit (P.π g⁻¹ P.unit),
    ← P.act_mul,mul_inv_cancel,map_one]
  rfl

theorem coeff_right (g k : Mat v) (h : k ∈ levelP v) : P.coeff (g*k) = P.coeff g := by
  rw [coeff,act_mul,act_level _ _ h,coeff]

theorem coeff_left (g k : Mat v) (h : k ∈ levelP v) : P.coeff (k*g) = P.coeff g := by
  have he := (P.π k).inner_map_map P.unit (P.π g P.unit)
  rw [P.act_level k h] at he
  rw [coeff,act_mul,he,coeff]

theorem coeff_center (r : (localRing v)ˣ) (g : Mat v) :
    P.coeff (scalar2 (r) * g) = centre v r * P.coeff g := by
  rw [coeff,act_mul,act_center,inner_smul_right,coeff]

theorem coeff_hecke (g : Mat v) :
    ∑ i : Ixp v, P.coeff (g * primeShift v i) =
      (Real.sqrt (prime v) : ℂ) * eigen v * P.coeff g := by
  simp only [coeff,P.act_mul]
  rw [← inner_sum,← map_sum,P.eigenvector,map_smul,inner_smul_right]

end Param
end
end Level23.Adelic.Uniform
