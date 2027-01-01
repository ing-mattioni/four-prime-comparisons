module
public import Level23.PlacePivot

/-! The Cartan decomposition at the unramified places, with a central factor. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable {v : Place}

theorem pivot_eqP (g : G (localRing v)) (hd : g 1 1 ≠ 0) :
    let d := Units.mk0 _ hd
    g = scalar2 d * upper (g 0 1 / d.val) * scale (g.det / d^2) 1 * lower (g 1 0 / d.val) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalar2,Matrix.scalar_apply,Matrix.diagonal_apply,scale,upper,lower,
      Matrix.mul_apply,Fin.sum_univ_two, Matrix.det_fin_two] <;> field_simp
  ring

private theorem det_leP (g : G (localRing v)) (hm : ∀ i j, ‖g i j‖ ≤ ‖g 1 1‖) :
    ‖g.det.val‖ ≤ ‖g 1 1‖^2 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,sub_eq_add_neg,sq]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hm _ _) (hm _ _) (norm_nonneg _) (norm_nonneg _)
  · rw [norm_neg,norm_mul]
    exact mul_le_mul (hm _ _) (hm _ _) (norm_nonneg _) (norm_nonneg _)

private theorem cartan_pivot (hv : v ≠ place23) (g : G (localRing v))
    (hm : ∀ i j, ‖g i j‖ ≤ ‖g 1 1‖) :
    ∃ (r : (localRing v)ˣ) (n : ℕ) (k l : levelP v),
      g = scalar2 r * k.val * scale (uniformizer v ^ n) 1 * l.val := by
  have hd : g 1 1 ≠ 0 := by
    intro he
    have hz (i j) : g i j = 0 := norm_le_zero_iff.mp (by simpa [he] using hm i j)
    apply g.det.ne_zero
    rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two]
    simp [hz]
  let d := Units.mk0 _ hd
  have hu : ‖(g.det / d^2).val‖ ≤ 1 := by
    rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,norm_div,norm_pow,
      div_le_iff₀ (pow_pos (norm_pos_iff.mpr d.ne_zero) _),one_mul]
    exact det_leP g hm
  have hb (i j : Fin 2) : ‖g i j / d.val‖ ≤ 1 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr d.ne_zero),one_mul]
    exact hm _ _
  obtain ⟨t,n,ht,he⟩ := unit_decomposeP _ hu
  refine ⟨d,n,⟨_,(levelP v).mul_mem (compact_upperP hv _ (hb 0 1)) (compact_scaleP hv t ht)⟩,
    ⟨_,compact_lowerP hv _ (hb 1 0)⟩,?_⟩
  have hs : scale (g.det / d^2) 1 = scale t 1 * scale (uniformizer v ^ n) 1 := by
    rw [← scale_mulP,one_mul,he]
  have h := pivot_eqP g hd
  change g = scalar2 d * upper (g 0 1 / d.val) * scale (g.det / d^2) 1 * lower (g 1 0 / d.val) at h
  rw [hs] at h
  simpa only [mul_assoc] using h

/-- At each prime away from 23, a diagonal matrix with nonnegative
power of the uniformizer represents every double coset modulo the center. -/
theorem cartan (hv : v ≠ place23) (g : G (localRing v)) :
    ∃ (r : (localRing v)ˣ) (n : ℕ) (k l : levelP v),
      g = scalar2 r * k.val * scale (uniformizer v ^ n) 1 * l.val := by
  obtain ⟨a,b,h⟩ := pivotP hv g
  obtain ⟨r,n,k,l,he⟩ := cartan_pivot hv _ h
  refine ⟨r,n,a⁻¹*k,l*b⁻¹,?_⟩
  calc
    g = a.val⁻¹ * (a.val * g * b.val) * b.val⁻¹ := by group
    _ = _ := by
      rw [he,scalar2, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← Matrix.GeneralLinearGroup.scalar_commute]
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc]

end
end Level23.Adelic
