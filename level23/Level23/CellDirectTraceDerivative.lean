module
public import Level23.CellDirectTraceResolvent

/-! The derivative of the reverse characteristic polynomial is
minus itself times the trace of the formal resolvent. -/
@[expose] public section
open PowerSeries
namespace Level23.Projective
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)

theorem det_resolvent :
    (M.charpolyRev : ℂ⟦X⟧) = (1 - (X : ℂ⟦X⟧) • C.mapMatrix M).det := by
  change Polynomial.coeToPowerSeries.ringHom _ = _
  rw [Matrix.charpolyRev,RingHom.map_det,map_sub,map_one]
  congr 2
  apply Matrix.ext
  intro i j
  simp [Matrix.map_apply]
  exact mul_comm _ _

theorem shift_resolvent :
    Polynomial.taylor (X : ℂ⟦X⟧) (M.charpolyRev.map PowerSeries.C) =
      (Polynomial.C.mapMatrix (1 - (X : ℂ⟦X⟧) • C.mapMatrix M) -
        (Polynomial.X : Polynomial ℂ⟦X⟧) • Polynomial.C.mapMatrix (C.mapMatrix M)).det := by
  let f := (Polynomial.compRingHom (Polynomial.X + Polynomial.C (X : ℂ⟦X⟧))).comp
    (Polynomial.mapRingHom (PowerSeries.C : ℂ →+* ℂ⟦X⟧))
  change f M.charpolyRev = _
  rw [Matrix.charpolyRev,RingHom.map_det,map_sub,map_one,map_sub,map_one,← sub_add_eq_sub_sub]
  congr 2
  apply Matrix.ext
  intro i j
  simp [f,Matrix.map_apply]
  ring

theorem differential :
    d⁄dX (M.charpolyRev : ℂ⟦X⟧) = -(M.charpolyRev : ℂ⟦X⟧) * (traceResolvent M).trace := by
  have he := det_linear ℂ⟦X⟧ (1 - (X : ℂ⟦X⟧) • C.mapMatrix M) (traceResolvent M)
  rw [resolvent_mul,← shift_resolvent,Polynomial.taylor_coeff_one,
    Polynomial.derivative_map,Polynomial.eval_map,Polynomial.eval₂_C_X_eq_coe,
    ← det_resolvent] at he
  rw [derivative_coe]
  exact he

end
end Level23.Projective
