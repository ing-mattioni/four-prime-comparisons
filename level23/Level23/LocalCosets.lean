module
public import Level23.PlaceLevel
public import Level23.HeckeOrbitHaar
public import Level23.LatticeTopology

/-! Local double cosets. A positive rational central shift turns the adelic
representatives into the conventional diag(p,1) representatives at p. -/
@[expose] public section
open NumberField Matrix.GeneralLinearGroup OMA.Mo131814
open scoped MatrixGroups
namespace Level23.Adelic.Orbit
open Automorphic
noncomputable section

variable (v : Place)
local instance (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

abbrev hpv : (prime v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).property
abbrev Ixp := HeckeIndices (prime v)

def qPrime : ℚˣ := Units.mk0 _ (Nat.cast_ne_zero.mpr (hpv v).ne_zero)
def scalarP : Fˣ := finiteUnit (principalUnit (qPrime v))
theorem scalarP_val : (scalarP v).val = (prime v : F) := by
  change qf (prime v : ℚ) = _
  rw [map_natCast]

def centerP : G F := scalar2 (scalarP v)
def shifts (i : Ixp v) := centerP v * (finiteRep (prime v) (hpv v) i.val)⁻¹
def primeShift (i : Ixp v) := atP v (shifts v i)

theorem base_shift : shifts v (base (prime v) (hpv v)) = scale (scalarP v) 1 := by
  rw [shifts,mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul,base_matrix]
  change Matrix.diagonal (fun _ => (scalarP v).val) = _
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [scale,scalarP_val,Matrix.mul_apply,Fin.sum_univ_two]

theorem scale_at (w : Place) :
    atP w (scale (scalarP v) 1) = scale (Units.map (pv w).toMonoidHom (scalarP v)) 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [atP_apply,scale]

theorem scale_level {w : Place} (u : (localRing w)ˣ) (hu : ‖u.val‖ = 1) :
    scale u 1 ∈ levelP w := by
  have H (r : (localRing w)ˣ) (hr : ‖r.val‖ = 1) : condP w (scale r 1) := by
    refine ⟨?_,by simp [scale],by simp [scale]⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [scale,hr]
  have hi : (scale u 1)⁻¹ = scale u⁻¹ 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scale]
  rw [levelP_iff,hi]
  exact ⟨H u hu,H u⁻¹ (by rw [Units.val_inv_eq_inv_val,norm_inv,hu,inv_one])⟩

theorem shift_away (i : Ixp v) {w : Place} (hw : w ≠ v) :
    atP w (shifts v i) ∈ levelP w := by
  have hb : atP w (shifts v (base (prime v) (hpv v))) ∈ levelP w := by
    rw [base_shift,scale_at]
    apply scale_level
    change ‖pv w (scalarP v).val‖ = 1
    rw [scalarP_val,map_natCast,other_norm hw]
  obtain ⟨k,hk,h⟩ := transitive (prime v) (hpv v) i
  have h' := (levelP w).mul_mem ((levelP w).inv_mem (atP_mem w hk))
    ((levelP w).mul_mem hb (atP_mem w h))
  rw [← map_inv,← map_mul,← map_mul] at h'
  unfold shifts at *
  have H : k⁻¹ * centerP v = centerP v * k⁻¹ := (scalar_commute (scalarP v) _).symm
  rw [← mul_assoc,← mul_assoc k⁻¹ (centerP v),H] at h'
  convert h' using 2
  group

end
end Level23.Adelic.Orbit
