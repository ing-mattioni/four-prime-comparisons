module
public import Level23.PSMeasure

/-! The maximal compact and the Iwahori subgroup. -/
@[expose] public section
open NumberField MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Classical ENNReal ComplexConjugate
namespace Level23.Adelic.Principal
open Orbit
noncomputable section

local instance instPrimePSMeasure (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable (v : Place)

def affine : G (localRing v) := weylP v * scale (uniformizer v) 1

theorem affine_sq : affine v * affine v = scalar2 (uniformizer v) := by
  rw [affine,weylP_scale, mul_assoc,← mul_assoc (weylP v),weylP_scale,mul_assoc,
    weylP_mul_self,mul_one,← scale_mulP,one_mul,mul_one,scalar2_scaleP]

theorem affine_conj (g : G (localRing v)) :
    (affine v)⁻¹ * g * affine v =
    affine v * g * (affine v)⁻¹ := by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul,← mul_assoc,← mul_assoc,
    affine_sq,eq_mul_inv_iff_mul_eq,mul_assoc,affine_sq,scalar2,
    Matrix.GeneralLinearGroup.scalar_commute]

def iw : Subgroup (G (localRing v)) :=
  ints v ⊓ (ints v).comap (MulAut.conj (affine v)).toMonoidHom

theorem iw_mem (g : G (localRing v)) :
    g ∈ iw v ↔ g ∈ ints v ∧ affine v * g * (affine v)⁻¹ ∈ ints v := Iff.rfl

theorem iw_swap (g : G (localRing v)) :
    affine v * g * (affine v)⁻¹ ∈ iw v ↔ g ∈ iw v := by
  have he : affine v * (affine v * g * (affine v)⁻¹) * (affine v)⁻¹ = g := by
    rw [← affine_conj v g]; group
  rw [iw_mem,he,iw_mem v g,and_comm]

theorem iw_open : IsOpen (iw v : Set (G (localRing v))) :=
  (ints_open v).inter ((ints_open v).preimage
    ((continuous_const.mul continuous_id).mul continuous_const))

theorem iw_compact : IsCompact (iw v : Set (G (localRing v))) :=
  (ints_compact v).of_isClosed_subset
    (OpenSubgroup.isClosed (⟨iw v,iw_open v⟩ : OpenSubgroup (G (localRing v)))) inf_le_left

private theorem affine_entries (g : G (localRing v)) :
    (affine v * g * (affine v)⁻¹).val =
      !![g 1 1, g 1 0 / (prime v : localRing v); (prime v : localRing v) * g 0 1, g 0 0] := by
  have hn : (prime v : localRing v) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [affine,weylP,scale,Matrix.mul_apply,Fin.sum_univ_two,uniformizer_val,
      div_eq_mul_inv,Matrix.vecMul,dotProduct]
  field_simp

private theorem affine_bound (g : G (localRing v)) (hg : g ∈ ints v) :
    (∀ i j, ‖(affine v * g * (affine v)⁻¹) i j‖ ≤ 1) ↔ ‖g 1 0‖ < 1 := by
  change integralP v g at hg
  have hp : ‖(prime v : localRing v)‖ < 1 := Padic.norm_p_lt_one
  have h : ‖g 1 0 / (prime v : localRing v)‖ ≤ 1 ↔ ‖g 1 0‖ < 1 := by
    have hn : (prime v : localRing v) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),one_mul,Padic.norm_p]
    simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (g 1 0) 0).symm
  have hm : ‖(prime v : localRing v) * g 0 1‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul hp.le (hg.1 0 1) (norm_nonneg _) zero_le_one).trans (by simp)
  simp only [affine_entries]
  constructor
  · intro hx
    exact h.mp (hx 0 1)
  intro hx i j
  fin_cases i <;> fin_cases j <;> first | exact hg.1 _ _ | exact h.mpr hx | exact hm

theorem iw_iff (g : G (localRing v)) :
    g ∈ iw v ↔ g ∈ ints v ∧ ‖g 1 0‖ < 1 := by
  rw [iw_mem]
  refine and_congr_right fun hg => ?_
  have hi := (ints v).inv_mem hg
  change integralP _ _ ↔ _
  rw [integralP,affine_bound v g hg, mul_inv_rev,inv_inv,mul_inv_rev,← mul_assoc,
    affine_bound v _ hi]
  refine and_iff_left_of_imp ?_
  intro h
  change integralP v g at hg
  have hd : ‖g 1 1‖ = 1 := by
    apply le_antisymm (hg.1 _ _)
    by_contra! h'
    have hmul := congrArg (fun x : G (localRing v) => x 1 1) (mul_inv_cancel g)
    simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,Units.val_one,Matrix.one_apply_eq]
      at hmul
    have hm := Padic.nonarchimedean (g 1 0 * g⁻¹ 0 1) (g 1 1 * g⁻¹ 1 1)
    rw [hmul,norm_one,norm_mul,norm_mul] at hm
    exact (not_lt.mpr hm) (max_lt
      ((mul_le_mul_of_nonneg_left (hg.2 _ _) (norm_nonneg _)).trans_lt (by rwa [mul_one]))
      ((mul_le_mul_of_nonneg_left (hg.2 _ _) (norm_nonneg _)).trans_lt (by rwa [mul_one])))
  have hmul := congrArg (fun x : G (localRing v) => x 1 0) (mul_inv_cancel g)
  simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,Units.val_one,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at hmul
  have hm := congrArg norm (eq_neg_of_add_eq_zero_right hmul)
  rw [norm_mul,hd,one_mul,norm_neg,norm_mul] at hm
  rw [hm]
  exact (mul_le_mul_of_nonneg_left (hg.2 _ _) (norm_nonneg _)).trans_lt (by rwa [mul_one])

end
end Level23.Adelic.Principal
