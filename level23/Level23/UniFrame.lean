module
public import Level23.UniShifts
public import Level23.UniWeight

/-! Evaluation of the finite translates on the positive real section. -/
@[expose] public section
open NumberField IsDedekindDomain Matrix.GeneralLinearGroup OMA.Mo131814
open scoped MatrixGroups Classical
namespace Level23.Adelic.Uniform.Datum
noncomputable section

variable (D : Datum) (v : Place) (g : G ℝ) (hg : 0 < g.det.val)
include hg

theorem translate_up (i : Fin (prime v)) :
    D.lift (join g 1 * embedP v (upper (-(i.val : localRing v)) * scale (uniformizer v) 1)) =
      LevelN.realValue D.form (repR v (some i) * g) := by
  let t := principalUnit (Orbit.qPrime v)⁻¹
  let y := join g 1 * embedP v (upper (-(i.val : localRing v)) * scale (uniformizer v) 1)
  have he : arch (scalar2 t) = scalar2 (realUnit t) :=
    Matrix.GeneralLinearGroup.map_scalar _ _
  have hx : 0 < (realUnit t).val := by
    change 0 < archRing (inj _)
    rw [arch_inj]
    change 0 < (((prime v : ℚ)⁻¹ : ℚ) : ℝ)
    have := (hpv v).pos
    push_cast
    positivity
  have ha : qReal (repQ v (some i)) * arch (y * scalar2 t) =
      repR v (some i) * g * scalar2 (realUnit t) := by
    unfold y
    rw [map_mul,map_mul,arch_join,arch_embedP,mul_one,he,← mul_assoc]
    rfl
  have hp : 0 < (repR v (some i) * g).det.val := by
    rw [map_mul,Units.val_mul]
    exact mul_pos (heckeR_pos _ _ _) hg
  have h : LevelN.Good D.N (y * scalar2 t) (repQ v (some i)) := by
    constructor
    · unfold y
      rw [map_mul,map_mul,finite_join,finite_embedP,one_mul]
      exact D.frame_up v i
    · rw [ha,map_mul,Units.val_mul]
      exact mul_pos hp (det_s_pos _)
  change LevelN.lift D.form y = _
  rw [← LevelN.scalar_principal D.form (Orbit.qPrime v)⁻¹ y,LevelN.lift_eq _ h,ha,
    LevelN.real_scalar _ _ hp,abs_of_pos hx,div_self (by exact_mod_cast hx.ne' :
      ((realUnit t).val : ℂ) ≠ 0),one_mul]

theorem translate_down (hv : ¬prime v ∣ D.N) :
    D.lift (join g 1 * embedP v (scale 1 (uniformizer v))) =
      D.χ (prime v) * LevelN.realValue D.form (repR v none * g) := by
  let y := join g 1 * embedP v (scale 1 (uniformizer v))
  let t := scalar2 (uniformizer v)
  have ha : qReal (repQ v none) * arch (y * embedP v t⁻¹) = repR v none * g := by
    unfold y
    rw [map_mul,map_mul,arch_join,arch_embedP,arch_embedP,mul_one,mul_one]
    rfl
  have h : LevelN.Good D.N (y * embedP v t⁻¹) (repQ v none) := by
    constructor
    · unfold y
      rw [map_mul,map_mul,finite_join,finite_embedP,finite_embedP,one_mul]
      exact D.frame_down v
    · rw [ha,map_mul,Units.val_mul]
      exact mul_pos (heckeR_pos _ _ _) hg
  have hw (x : G A) : D.lift (x * embedP v t) = D.χ (prime v) * D.lift x := by
    unfold t
    rw [← toPadic_localPrime,embedP_scalar]
    exact (D.props.action (asIdele v (localPrime v)) x).trans
      (congrArg (· * D.lift x) (D.props.prime v hv))
  have hx := hw (y * embedP v t⁻¹)
  rw [map_inv,inv_mul_cancel_right] at hx
  have hr := LevelN.lift_eq D.form h
  rw [ha,map_inv] at hr
  exact hx.trans (congrArg (D.χ (prime v) * ·) hr)

end
end Level23.Adelic.Uniform.Datum
