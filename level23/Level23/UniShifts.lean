module
public import Level23.UniLevel
public import Level23.AdelicEigen

/-! Rational frames for all p translates and the optional extra translate.
The former use a principal central correction and the latter a local one. -/
@[expose] public section
open NumberField IsDedekindDomain Matrix.GeneralLinearGroup OMA.Mo131814
open scoped MatrixGroups Classical
namespace Level23.Adelic.Uniform
noncomputable section

local instance factUniShifts (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩
variable (v : Place)
abbrev hpv : (prime v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).property
abbrev repQ := heckeQ (prime v) (hpv v)
abbrev repR := heckeR (prime v) (hpv v)

def uAt (w : Place) := Units.map (pv w).toMonoidHom (Orbit.scalarP v)

theorem uAt_val (w : Place) : (uAt v w).val = (prime v : localRing w) := by
  change pv w (Orbit.scalarP v).val = _
  rw [Orbit.scalarP_val,map_natCast]

theorem uAt_self : uAt v v = uniformizer v := Units.ext (uAt_val v v)

theorem rep_some (i : Fin (prime v)) (w : Place) :
    atP w (qFinite (repQ v (some i))) = scale 1 (uAt v w) * upper (i.val : localRing w) := by
  ext a b
  rw [atP_apply]
  change pv w (qf ((heckeRep (prime v) (some i) a b : ℤ) : ℚ)) = _
  fin_cases a <;> fin_cases b <;>
    simp [heckeRep,scale,upper,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,uAt_val]

theorem rep_none (w : Place) :
    atP w (qFinite (repQ v none)) = scale (uAt v w) 1 := by
  ext a b
  rw [atP_apply]
  change pv w (qf ((heckeRep (prime v) none a b : ℤ) : ℚ)) = _
  fin_cases a <;> fin_cases b <;> simp [heckeRep,scale,uAt_val]

theorem finite_corrector (w : Place) :
    atP w (finitePart (scalar2 (principalUnit (Orbit.qPrime v)⁻¹))) =
      (scalar2 (uAt v w))⁻¹ := by
  rw [map_inv,map_inv,map_inv,map_inv,scalar_atP]
  rfl

theorem upper_cancel {R : Type} [CommRing R] (x : R) : upper x * upper (-x) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]

namespace Datum
variable (D : Datum)

theorem frame_up (i : Fin (prime v)) :
    qFinite (repQ v (some i)) *
      (singleP v (upper (-(i.val : localRing v)) * scale (uniformizer v) 1) *
        finitePart (scalar2 (principalUnit (Orbit.qPrime v)⁻¹))) ∈ LevelN.K1 D.N := by
  rw [D.level_all]
  intro w
  let _ := D.spec w
  rw [map_mul,map_mul,rep_some,finite_corrector]
  by_cases hw : w = v
  · subst w
    rw [atP_self,uAt_self,← mul_assoc,← mul_assoc _ (upper _) (scale _ _),mul_assoc _ (upper _) (upper _),
      upper_cancel,mul_one,← scale_mulP,one_mul,mul_one,← scalar2_scaleP,mul_inv_cancel]
    exact (D.K v).one_mem
  rw [atP_ne hw,one_mul,← map_inv,mul_assoc,← scalar_commute,← mul_assoc,scalar2_scaleP,
    ← scale_mulP,one_mul,mul_inv_cancel]
  apply (D.K w).mul_mem
  · apply scale_levelP (v := w)
    rw [Units.val_inv_eq_inv_val,norm_inv,uAt_val,other_norm hw,inv_one]
  · exact upper_levelP _ (by simpa using (Padic.norm_int_le_one (p := prime w) (i.val : ℤ)))

theorem frame_down :
    qFinite (repQ v none) * (singleP v (scale 1 (uniformizer v)) *
      singleP v (scalar2 (uniformizer v))⁻¹) ∈ LevelN.K1 D.N := by
  rw [D.level_all]
  intro w
  let _ := D.spec w
  rw [map_mul,map_mul,rep_none]
  by_cases hw : w = v
  · subst w
    rw [atP_self,atP_self,uAt_self,← mul_assoc,← scale_mulP,mul_one,one_mul,
      ← scalar2_scaleP,mul_inv_cancel]
    exact (D.K v).one_mem
  rw [atP_ne hw,atP_ne hw,one_mul,mul_one]
  exact scale_levelP _ (by rw [uAt_val,other_norm hw])

end Datum
end
end Level23.Adelic.Uniform
