module
public import Level23.SiegelBase

/-!
A finite-volume cover for the integral modular group. The high horizontal
strips are bounded geometrically using two disjoint copies compressed into
the previous strip by determinant-one real matrices.
-/
@[expose] public section
open MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups Pointwise ENNReal
namespace Level23.Adelic
namespace Siegel
noncomputable section

def shrink (b : ℝ) : SL(2,ℝ) := ⟨!![1/2, b; 0, 2], by norm_num⟩

theorem shrink_act (b : ℝ) (z : ℍ) :
    ((shrink b • z : ℍ) : ℂ) = z / 4 + (b : ℂ) / 2 := by
  rw [coe_specialLinearGroup_apply]
  simp [shrink]
  ring

theorem shrink_re (b : ℝ) (z : ℍ) : (shrink b • z).re = z.re / 4 + b/2 := by
  change ((shrink b • z : ℍ) : ℂ).re = _
  rw [shrink_act]
  norm_num [Complex.div_re,Complex.normSq_ofNat]

theorem shrink_im (b : ℝ) (z : ℍ) : (shrink b • z).im = z.im / 4 := by
  change ((shrink b • z : ℍ) : ℂ).im = _
  rw [shrink_act]
  norm_num [Complex.div_im,Complex.normSq_ofNat]

def box (n : ℕ) : Set ℍ := {z | |z.re| ≤ 1/2 ∧ 4^n / 2 ≤ z.im ∧ z.im ≤ 4^(n+1) / 2}

def strip (n : ℕ) : Set SL(2,ℝ) := {g | g • I ∈ box n}

theorem compact_box (n : ℕ) : IsCompact (box n) := by
  let R : Set (ℝ × ℝ) :=
    Set.Icc (-(1/2)) (1/2) ×ˢ Set.Icc (4^n / 2) (4^(n+1) / 2)
  have hc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff,
      Complex.equivRealProdCLM.toHomeomorph.isEmbedding.isCompact_iff]
  convert hc using 1
  ext ⟨x,y⟩
  rw [Set.image_image]
  change (∃ z : ℍ, z ∈ box n ∧ (z.re,z.im) = (x,y)) ↔
    (- (1/2) ≤ x ∧ x ≤ 1/2) ∧ (4^n / 2 ≤ y ∧ y ≤ 4^(n+1) / 2)
  constructor
  · rintro ⟨z,h,hz⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    exact ⟨abs_le.mp h.1,h.2⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨⟨x,y⟩,show 0 < y from lt_of_lt_of_le (by positivity) hy.1⟩,
      ⟨abs_le.mpr hx,hy⟩,rfl⟩

theorem compact_strip (n : ℕ) : IsCompact (strip n) :=
  isProperMap_smul_I.isCompact_preimage (compact_box n)

theorem shrink_into (n : ℕ) {b : ℝ} (hb : |b| ≤ 1/2) :
    shrink b • strip (n+1) ⊆ strip n := by
  rintro _ ⟨g,⟨h,h₁,h₂⟩,rfl⟩
  change (shrink b * g) • I ∈ box n
  rw [mul_smul]
  simp only [box,Set.mem_ofPred_eq,shrink_re,shrink_im]
  rw [abs_le] at hb h ⊢
  simp only [pow_succ] at *
  constructor
  · constructor <;> linarith
  · constructor <;> linarith

theorem shrink_disjoint (n : ℕ) :
    Disjoint (shrink (1/2) • strip n) (shrink (-(1/2)) • strip n) := by
  rw [Set.disjoint_left]
  rintro _ ⟨g,hg,rfl⟩ ⟨g',hg',e⟩
  change shrink _ * g' = shrink _ * g at e
  have h := congrArg (fun x : SL(2,ℝ) => (x • I).re) e
  simp only [mul_smul,shrink_re] at h
  have h₁ := abs_le.mp hg.1
  have h₂ := abs_le.mp hg'.1
  linarith

variable (μ : Measure SL(2,ℝ)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]

omit [IsFiniteMeasureOnCompacts μ] in
theorem half_bound (n : ℕ) : μ (strip (n+1)) ≤ μ (strip n) / 2 := by
  apply (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))).mpr
  rw [mul_two]
  have h := measure_mono (μ := μ)
    (Set.union_subset (shrink_into n (b := 1/2) (by norm_num))
      (shrink_into n (b := -(1/2)) (by norm_num)))
  rwa [measure_union (shrink_disjoint _) ((compact_strip _).measurableSet.const_smul _),
    measure_smul,measure_smul] at h

omit [IsFiniteMeasureOnCompacts μ] in
theorem geo_bound (n : ℕ) : μ (strip n) ≤ μ (strip 0) * (2⁻¹)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc,← div_eq_mul_inv]
    exact (half_bound μ n).trans (ENNReal.div_le_div_right ih _)

theorem finite_cover : μ (⋃ n, strip n) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (geo_bound μ)))
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  exact ENNReal.mul_ne_top (compact_strip 0).measure_lt_top.ne (by norm_num)

theorem translate_strip (x : SL(2,ℝ)) :
    ∃ γ : SL(2,ℤ), Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * x ∈ ⋃ n, strip n := by
  obtain ⟨γ,hγ⟩ := exists_smul_mem_fd (x • I)
  have hy : 1 ≤ 2 * (γ • (x • I)).im := by
    nlinarith [three_le_four_mul_im_sq_of_mem_fd hγ,(γ • (x • I)).im_pos]
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near hy (by norm_num : (1:ℝ) < 4)
  refine ⟨γ,Set.mem_iUnion.mpr ⟨n,?_⟩⟩
  change (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * x) • I ∈ box n
  rw [mul_smul]
  change γ • (x • I) ∈ box n
  exact ⟨hγ.2,by linarith,by linarith⟩

end
end Siegel

theorem siegel_cover (μ : Measure SL(2,ℝ)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] :
    ∃ S : Set SL(2,ℝ), MeasurableSet S ∧ μ S ≠ ⊤ ∧ ∀ x : SL(2,ℝ),
      ∃ γ : SL(2,ℤ), Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * x ∈ S :=
  ⟨_,MeasurableSet.iUnion (fun n => (Siegel.compact_strip n).measurableSet),
    Siegel.finite_cover μ,Siegel.translate_strip⟩

end Level23.Adelic
