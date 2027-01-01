module
public import Level23.LocalCosets
public import Level23.PlaceUniform
public import Level23.PlacePivot

/-! The two types of representative at a single finite place. -/
@[expose] public section
open NumberField Matrix.GeneralLinearGroup OMA.Mo131814
open scoped MatrixGroups Classical
namespace Level23.Adelic.Orbit
noncomputable section

variable (v : Place)
local instance (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

def upIndex (i : Fin (prime v)) : Ixp v := ⟨some i,Or.inr rfl⟩

theorem center_at : atP v (centerP v) = scale (uniformizer v) (uniformizer v) := by
  ext a b
  rw [atP_apply]
  change pv v (Matrix.diagonal (fun _ : Fin 2 => (scalarP v).val) a b) = _
  fin_cases a <;> fin_cases b <;> simp [scale,scalarP_val,uniformizer_val]

theorem prime_up (i : Fin (prime v)) :
    primeShift v (upIndex v i) =
      upper (-(i.val : localRing v)) * scale (uniformizer v) 1 := by
  let r := atP v (finiteRep (prime v) (hpv v) (some i))
  have hr (a b : Fin 2) : r a b = !![(1 : localRing v), ↑i.val; 0, ↑(prime v)] a b := by
    unfold r
    rw [atP_apply,some_val]
    fin_cases a <;> fin_cases b <;> simp
  rw [primeShift,shifts,map_mul,map_inv,mul_inv_eq_iff_eq_mul]
  change atP v (centerP v) = _ * r
  rw [center_at]
  ext a b
  simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,hr]
  fin_cases a <;> fin_cases b <;>
    simp [scale,uniformizer_val,upper,mul_comm]

theorem local_diamond (hv : v ≠ place23) (δ : SL(2, ℤ)) :
    atP v (qFinite (modRat δ)) ∈ levelP v := by
  apply (levelP_away hv _).mpr
  have he (γ : SL(2, ℤ)) (a b : Fin 2) :
      ‖atP v (qFinite (modRat γ)) a b‖ ≤ 1 := by
    rw [atP_apply]
    change ‖pv v (qf ((γ a b : ℤ) : ℚ))‖ ≤ 1
    rw [map_intCast,map_intCast]
    exact Padic.norm_int_le_one _
  refine ⟨he _,?_⟩
  rw [← map_inv,← map_inv,← map_inv]
  exact he _

theorem prime_down (h : heckeAllowed (prime v) none) :
    ∃ k ∈ levelP v, primeShift v ⟨none,h⟩ = scale 1 (uniformizer v) * k := by
  have hv : v ≠ place23 := by
    intro he
    subst v
    simp [heckeAllowed,prime23] at h
  let δ := diamond (prime v) (hpv v) none
  refine ⟨_,(levelP v).inv_mem (local_diamond v hv δ),?_⟩
  let r := atP v (qFinite (heckeQ (prime v) (hpv v) none))
  have hr (a b : Fin 2) : r a b = !![(prime v : localRing v), 0; 0, 1] a b := by
    change pv v (qf (((heckeRep (prime v) none a b : ℤ) : ℚ))) = _
    fin_cases a <;> fin_cases b <;> simp [heckeRep]
  simp only [primeShift,shifts,finiteRep,rep,map_mul,map_inv,mul_inv_rev,← mul_assoc]
  congr 1
  rw [mul_inv_eq_iff_eq_mul]
  change atP v (centerP v) = _ * r
  rw [center_at]
  ext a b
  simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,hr]
  fin_cases a <;> fin_cases b <;>
    simp [scale,uniformizer_val]

end
end Level23.Adelic.Orbit
