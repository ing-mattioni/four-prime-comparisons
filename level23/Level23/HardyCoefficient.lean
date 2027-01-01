module
public import Level23.HardyAnalytic

/-! Closed formula for the real factor of the global normalized
Petersson matrix coefficient. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic
open Form Arch
noncomputable section

def infinityCoeff (g : G ℝ) : ℂ :=
  if 0 < g.det.val then weight g * (2 * Complex.I / (↑(g • I : ℍ) + Complex.I)) else 0

namespace Form

variable (B : Form)
theorem real_unitCoeff (g : G ℝ) :
    B.unitCoeff (realInc g) = ⟪B.pure,B.archRep g B.pure⟫_ℂ := by
  change ⟪B.vector,B.archRep g B.vector⟫_ℂ / ⟪B.vector,B.vector⟫_ℂ = _
  rw [pure,map_smul,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,
    map_inv₀,Complex.conj_ofReal,div_eq_mul_inv,sq,mul_inv]
  change ⟪B.vector,B.archRep g B.vector⟫_ℂ * ((‖B.vector‖ : ℂ)⁻¹ * (‖B.vector‖ : ℂ)⁻¹) = _
  ring

theorem real_coefficient (hh : B.ArchHolomorphic) (g : G ℝ) :
    B.unitCoeff (realInc g) = infinityCoeff g := by
  rw [real_unitCoeff,infinityCoeff]
  rcases g.det.ne_zero.lt_or_gt with hg|hg
  · have hp : 0 < (J*g).det.val := by
      rw [map_mul,det_J,Units.val_mul,Units.val_neg,Units.val_one,neg_one_mul]
      exact neg_pos.mpr hg
    have H := congrArg (B.archRep J) (B.wave_raw (J*g) hp)
    rw [← rep_mul,← mul_assoc,← sq,J_sq,one_mul,map_smul] at H
    rw [H,inner_smul_right,scalar_reflected _ hh,mul_zero,ite_eq_right (not_lt.mpr hg.le)]
  · rw [wave_raw _ _ hg,inner_smul_right,scalar_wave _ hh,ite_eq_left hg]

end Form

theorem real_matrix_coefficient (g : G ℝ) :
    ⟪Sz (false,I),infinityAction g (Sz (false,I))⟫_ℂ = infinityCoeff g := by
  rw [← hardyEmbedding.inner_map_map,hardyEmbedding_intertwines,hardyEmbedding_pure,
    ← petersson.real_unitCoeff,petersson.real_coefficient weak_holomorphic]

theorem global_explicit_infinity (g : G A) :
    petersson.unitCoeff g = infinityCoeff (arch g) *
      ∏' v, petersson.localCoeff v (atP v (finitePart g)) := by
  rw [global_matrix_coefficient,petersson.real_coefficient weak_holomorphic]

end
end Level23.Adelic.Automorphic
