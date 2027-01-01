module
public import Level23.SplZetaResolvent
public import Level23.SplZetaTorsion
public import Level23.SplSignUnits

/-! Special values and the class number–regulator relation in
the S₃ extension, with all torsion factors determined. -/
@[expose] public section
open NumberField NumberField.InfinitePlace NumberField.Units Complex Filter Topology
open Level23.Reciprocity
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section

variable (m : Parameter)

theorem quadratic_residue :
    dedekindZeta_residue (E m) = Real.pi * classNumber (E m) / Real.sqrt (level m) := by
  have ha : |(NumberField.discr (E m) : ℝ)| = (level m : ℝ) := by
    change _ = ((NumberField.discr (E m)).natAbs : ℝ)
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [dedekindZeta_residue_def,quadratic_torsion,quadratic_regulator,ha,
    (quadratic_signature m).1,(quadratic_signature m).2,pow_zero,pow_one,Nat.cast_ofNat]
  ring

theorem quadratic_value_one :
    signL m 1 = ((Real.pi * classNumber (E m) / Real.sqrt (level m) : ℝ) : ℂ) := by
  rw [sign_residue,quadratic_residue]

theorem normal_closure_residue :
    dedekindZeta_residue (L m) =
      4 * Real.pi ^ 3 / Real.sqrt (level m) ^ 3 * (regulator (L m) * classNumber (L m)) := by
  have ha : |(NumberField.discr (L m) : ℝ)| = (level m : ℝ)^3 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,Geom.splitting_discriminant,
      Nat.cast_pow]
  have hs : Real.sqrt ((level m : ℝ)^3) = Real.sqrt (level m) ^ 3 := by
    rw [pow_succ,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),
      pow_succ,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [dedekindZeta_residue_def,splitting_torsion,ha,hs,
    (splitting_signature m).1,(splitting_signature m).2,pow_zero,Nat.cast_ofNat]
  ring

variable {m} (h : System m)

include h

theorem splitting_value_one :
    signL m 1 * ordinary m (disc m) (level m) 1 ^ 2 = (dedekindZeta_residue (L m) : ℂ) := by
  refine special_from_ideals (fun s => signL m s * ordinary m (disc m) (level m) s ^ 2)
    ((sign_entire m).1.mul (h.analytic.ordinary_holo.pow 2)) ?_
  intro s hs
  rw [splitting_dedekind h hs,mul_assoc]

theorem splitting_residue :
    Tendsto (fun s : ℂ => (s-1) * splittingZeta m s) (𝓝[≠] 1)
      (𝓝 (dedekindZeta_residue (L m) : ℂ)) := by
  rw [← splitting_value_one h]
  have ht := ((sign_entire m).1.mul (h.analytic.ordinary_holo.pow 2)).continuous.tendsto 1
  simpa only [one_mul,splittingZeta,mul_assoc,Pi.mul_apply,Pi.pow_apply] using riemannZeta_residue_one.mul
    (ht.mono_left nhdsWithin_le_nhds)

theorem residue_relation :
    dedekindZeta_residue (L m) =
      dedekindZeta_residue (E m) * dedekindZeta_residue (Geom.F m) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← h.cubicZeta.special_value,
    ← sign_residue,splitting_value_one h]

theorem class_number_relation :
    regulator (L m) * classNumber (L m) =
      classNumber (E m) * (regulator (Geom.F m) * classNumber (Geom.F m))^2 := by
  have hp : (0 : ℝ) < level m := by exact_mod_cast level_pos m
  have hn : (4 * Real.pi ^ 3 / Real.sqrt (level m) ^ 3) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [← normal_closure_residue,residue_relation h,quadratic_residue]
  have hc := h.cubicZeta.class_number_formula
  rw [h.cubicZeta.special_value,Complex.ofReal_inj] at hc
  rw [hc]
  ring

end
end Level23.Artin.CubicFamily.Split
