module
public import Level23.UniData
public import Level23.AdelicEigen

/-! Classical Hecke normalization at the real component. -/
@[expose] public section
open NumberField UpperHalfPlane OMA.Mo131814
open scoped MatrixGroups
namespace Level23.Adelic.Uniform.Datum
noncomputable section
variable (D : Datum)

theorem real_weight (g : G ℝ) :
    LevelN.realValue D.form g = weight g * D.form (g • I) := by
  rw [LevelN.realValue,weight]; ring

variable (p : ℕ) (hp : p.Prime)

theorem weighted (g : G ℝ) (hg : 0 < g.det.val) (i : Option (Fin p)) :
    LevelN.realValue D.form (heckeR p hp i * g) =
      (Real.sqrt p : ℂ) * weight g *
        (D.form (heckeR p hp i • (g • I)) / denom (heckeR p hp i) ↑(g • I)) := by
  rw [LevelN.realValue, weight, map_mul, Units.val_mul, heckeR_det, mul_smul,
    Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, denom_cocycle_σ, σ, ite_eq_left hg,
    ContinuousAlgEquiv.refl_apply]
  ring

theorem weighted_none (g : G ℝ) (hg : 0 < g.det.val) :
    LevelN.realValue D.form (heckeR p hp none * g) =
      (Real.sqrt p : ℂ) * weight g * D.form (ofComplex ((p : ℂ) * ↑(g • I))) := by
  rw [D.weighted p hp g hg, ← heckeR_smul_none p hp (g • I), ofComplex_apply]
  simp [denom, heckeR_matrix, heckeRep]

theorem weighted_some (g : G ℝ) (hg : 0 < g.det.val) (j : Fin p) :
    LevelN.realValue D.form (heckeR p hp (some j) * g) =
      (Real.sqrt p : ℂ) * weight g *
        (D.form (ofComplex (((↑(g • I) : ℂ) + j.val) / p)) / p) := by
  rw [D.weighted p hp g hg, ← heckeR_smul_some p hp j (g • I), ofComplex_apply]
  simp [denom, heckeR_matrix, heckeRep]

theorem real_eigen (g : G ℝ) (hg : 0 < g.det.val) :
    D.χ p * LevelN.realValue D.form (heckeR p hp none * g) +
    ∑ j : Fin p, LevelN.realValue D.form (heckeR p hp (some j) * g) =
      (Real.sqrt p : ℂ) * D.a p * LevelN.realValue D.form g := by
  rw [D.weighted_none p hp g hg]
  simp_rw [D.weighted_some p hp g hg]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  have h := D.hecke p hp (g • I)
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [D.real_weight]
  linear_combination (Real.sqrt p : ℂ) * weight g * h

end
end Level23.Adelic.Uniform.Datum
