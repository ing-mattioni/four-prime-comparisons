module
public import Level23.PSAction

/-! The Fricke element normalizes K₁ after removing the determinant. -/
@[expose] public section
open NumberField MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Classical ENNReal ComplexConjugate
namespace Level23.Adelic.Principal
open Orbit
noncomputable section

local instance instPrimePSFricke (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩


variable {v : Place}

private theorem det_le (k : Mat v) (hk : k ∈ ints v) : ‖k.det.val‖ ≤ 1 := by
  change integralP _ _ at hk
  rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hk.1 _ _)).trans (hk.1 _ _)
  · rw [norm_neg,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hk.1 _ _)).trans (hk.1 _ _)

theorem det_norm (k : Mat v) (hk : k ∈ ints v) : ‖k.det.val‖ = 1 := by
  have hi := det_le k⁻¹ ((ints v).inv_mem hk)
  rw [map_inv] at hi
  refine le_antisymm (det_le k hk) ?_
  have he : ‖k.det.val‖ * ‖(k.det⁻¹).val‖ = 1 := by
    rw [← norm_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,norm_one]
  exact he.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) hi)

private theorem det_inv_entry (k : Mat v) :
    (k.det⁻¹).val * k 0 0 = k⁻¹ 1 1 := by
  have h₀ := congrArg (fun x : Mat v => x 0 1) (mul_inv_cancel k)
  have h₁ := congrArg (fun x : Mat v => x 1 1) (mul_inv_cancel k)
  simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,Units.val_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.one_apply_eq] at h₀ h₁
  apply mul_left_cancel₀ k.det.ne_zero
  rw [← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul,
    Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two]
  linear_combination k 1 0 * h₀ - k 0 0 * h₁

def opposite (k : Mat v) : Mat v :=
  scalar2 (k.det⁻¹) * ((affine v)⁻¹ * k * affine v)

theorem opposite_inv (k : Mat v) : (opposite k)⁻¹ = opposite k⁻¹ := by
  rw [opposite,opposite,show (k⁻¹).det = k.det⁻¹ by rw [map_inv],inv_inv,mul_inv_rev,
    ← map_inv,inv_inv,scalar2,
    Matrix.GeneralLinearGroup.scalar_commute]
  congr 1
  group

theorem affine_corner (k : Mat v) :
    ((affine v)⁻¹ * k * affine v) 1 1 = k 0 0 := by
  rw [affine_conj]
  have hn := (uniformizer v).ne_zero
  simp [affine,weylP,scale,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct]
  field_simp

theorem opposite_corner (k : Mat v) : opposite k 1 1 = k⁻¹ 1 1 := by
  rw [opposite,scalar2_scaleP,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
  simpa [scale,affine_corner] using det_inv_entry k

theorem scalar_iw (r : (localRing v)ˣ) (hr : ‖r.val‖ = 1) : scalar2 r ∈ iw v := by
  rw [scalar2_scaleP,iw_iff]
  refine ⟨?_,by simp [scale]⟩
  change integralP _ _
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [scale,hr]

theorem opposite_iw (k : Mat place23) (hk : k ∈ levelP place23) :
    opposite k ∈ iw place23 := by
  have hi := level_le_ints _ hk
  have hw : k ∈ iw place23 :=
    (iw_iff _ _).mpr ⟨hi,((levelP_iff _ _).mp hk).1.2.1.trans_lt small23⟩
  have hd := det_norm k⁻¹ ((ints _).inv_mem hi)
  rw [map_inv] at hd
  rw [opposite,affine_conj]
  exact (iw _).mul_mem (scalar_iw _ hd) ((iw_swap _ _).mpr hw)

theorem opposite_cond (k : Mat place23) (hk : k ∈ levelP place23) :
    condP place23 (opposite k) := by
  obtain ⟨hi,hw⟩ := (iw_iff _ _).mp (opposite_iw k hk)
  change integralP _ _ at hi
  refine ⟨hi.1,?_,?_⟩
  · rw [show (23 : localRing place23) = (prime place23 : localRing place23) by
      exact_mod_cast prime23.symm,Padic.norm_p]
    simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (opposite k 1 0) 0).mp
      (by simpa using hw)
  · rw [opposite_corner]
    exact ((levelP_iff _ _).mp hk).2.2.2

theorem opposite_level (k : Mat place23) (hk : k ∈ levelP place23) :
    opposite k ∈ levelP place23 := by
  rw [levelP_iff,opposite_inv]
  exact ⟨opposite_cond _ hk,opposite_cond _ ((levelP _).inv_mem hk)⟩

end
end Level23.Adelic.Principal
