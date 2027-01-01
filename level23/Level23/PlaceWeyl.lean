module
public import Level23.PlaceCartan

/-! The local Weyl element and integral elementary matrices. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable {v : Place}

theorem weylP_mul_self (v : Place) : weylP v * weylP v = 1 :=
  Units.ext (weylP v).val_inv

theorem weylP_upper (x : localRing v) : weylP v * upper x = lower x * weylP v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylP,upper,lower,Matrix.mul_apply,Fin.sum_univ_two]

theorem weylP_scale (x y : (localRing v)ˣ) :
    weylP v * scale x y = scale y x * weylP v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylP,scale,Matrix.mul_apply,Fin.sum_univ_two]

theorem scalar2_scaleP (x : (localRing v)ˣ) : scalar2 x = scale x x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalar2,Matrix.scalar_apply,scale]

theorem upper_levelP (t : localRing v) (ht : ‖t‖ ≤ 1) : upper t ∈ levelP v := by
  apply (levelP_iff v _).mpr
  constructor <;> refine ⟨?_,?_,?_⟩
  all_goals first | intro i j; fin_cases i <;> fin_cases j <;> simp [upper,ht] | simp [upper]

theorem scale_levelP (t : (localRing v)ˣ) (ht : ‖t.val‖ = 1) : scale t 1 ∈ levelP v := by
  apply (levelP_iff v _).mpr
  constructor <;> refine ⟨?_,?_,?_⟩
  all_goals first | intro i j; fin_cases i <;> fin_cases j <;> simp [scale,ht] | simp [scale]

theorem lower_levelP (t : localRing v) (ht : ‖t‖ < 1) : lower t ∈ levelP v := by
  by_cases hv : v = place23
  · have h23 : (23 : localRing v) = (prime v : localRing v) := by
      exact_mod_cast (show prime v = 23 by rw [hv,prime23]).symm
    have hu : ‖t‖ ≤ ‖(23 : localRing v)‖ := by
      rw [h23,Padic.norm_p]
      simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one t 0).mp (by simpa using ht)
    apply (levelP_iff v _).mpr
    constructor <;> refine ⟨?_,?_,?_⟩
    all_goals first | intro i j; fin_cases i <;> fin_cases j <;> simp [lower,ht.le] | simp [lower,hu]
  · exact compact_lowerP hv _ ht.le

theorem unit_zdecomposeP (u : (localRing v)ˣ) :
    ∃ (t : (localRing v)ˣ) (n : ℤ), ‖t.val‖ = 1 ∧ u = t * uniformizer v ^ n := by
  refine ⟨u / uniformizer v ^ u.val.valuation,_,?_,(div_mul_cancel _ _).symm⟩
  rw [Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val,uniformizer_val,norm_div,
    Padic.norm_p_zpow,← Padic.norm_eq_zpow_neg_valuation u.ne_zero,
    div_self (norm_ne_zero_iff.mpr u.ne_zero)]

end
end Level23.Adelic
