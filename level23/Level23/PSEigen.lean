module
public import Level23.PSAction
public import Level23.PSHecke

/-! Central action, local eigenvector and normalized matrix coefficient of the induced representation. -/
@[expose] public section
open NumberField IsDedekindDomain OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSEig (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

open Orbit
namespace Param
variable (P : Param v)

theorem translate_scalar (t : (localRing v)ˣ) (f : P.smooth) :
    P.translate (scalar2 t) f = omegaP v (fromPadic v t) • f := by
  ext g
  rw [translate_apply,scalar2,← Matrix.GeneralLinearGroup.scalar_commute]
  change f.val (scalar2 t * g) = omegaP v (fromPadic v t) * f.val g
  rw [f.property.2 _ (by rw [scalar2_scaleP]; simp [scale]),P.factor_scalar]

theorem act_center (r : (v.adicCompletion ℚ)ˣ) (x : P.H) :
    P.π (scalar2 (toPadic v r)) x = omegaP v r • x := by
  refine P.dense.induction_on x (isClosed_eq (P.π _).continuous
    (continuous_const_smul _ : Continuous (fun y : P.H => omegaP v r • y))) ?_
  intro f
  have he : fromPadic v (toPadic v r) = r :=
    Units.ext ((pad v).symm_apply_apply _)
  rw [π_embed,translate_scalar,he,map_smul]

theorem sum_translate :
    ∑ i : Ixp v, P.translate (primeShift v i) P.seed =
      ((Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ)) • P.seed := by
  ext x
  rw [Submodule.coe_sum,Finset.sum_apply]
  exact P.hecke x

theorem eigen :
    ∑ i : Ixp v, P.π (primeShift v i) P.unit =
      ((Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ)) • P.unit := by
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

theorem coeff_center (r : (v.adicCompletion ℚ)ˣ) (g : Mat v) :
    P.coeff (scalar2 (toPadic v r) * g) = omegaP v r * P.coeff g := by
  rw [coeff,act_mul,act_center,inner_smul_right,coeff]

theorem coeff_hecke (g : Mat v) :
    ∑ i : Ixp v, P.coeff (g * primeShift v i) =
      (Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ) * P.coeff g := by
  simp only [coeff,P.act_mul]
  rw [← inner_sum,← map_sum,P.eigen,map_smul,inner_smul_right]

end Param

end
end Level23.Adelic.Principal
