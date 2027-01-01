module
public import Level23.LatticeCentral
public import Level23.SiegelAdelic
public import Level23.LatticeUnimodular

/-! A measurable domain for the rational lattice and the discrete real scalars. -/
@[expose] public section
open NumberField Topology Matrix.GeneralLinearGroup MeasureTheory
open scoped MatrixGroups ENNReal
namespace Level23.Adelic.Automorphic
noncomputable section

def near : Set (G A) :=
  {x | finitePart x ∈ K1} ∩ {x | (arch x).det.val ∈ Set.Ioo (1/4 : ℝ) 4} ∩
    ⋂ i : Fin 2, ⋂ j : Fin 2, {x | arch x i j - (1 : G ℝ) i j ∈ Set.Ioo (-1 : ℝ) 1}

theorem near_open : IsOpen near := by
  have hd : Continuous (fun x : G ℝ => x.det.val) := Units.continuous_val.matrix_det
  exact ((K1_open.preimage finite_cont).inter (isOpen_Ioo.preimage (hd.comp arch_cont))).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
     isOpen_Ioo.preimage (((Units.continuous_val.matrix_elem i j).comp arch_cont).sub continuous_const))

theorem near_one : 1 ∈ near := by
  simp [near,Set.mem_Ioo]
  norm_num

theorem near_trivial (γ : lattice) (hγ : γ.val ∈ near) : γ.val = 1 := by
  obtain ⟨q,n,h⟩ := γ.property
  rw [← h] at hγ ⊢
  obtain ⟨⟨hf,hd⟩,h⟩ := hγ
  change finitePart _ ∈ K1 at hf
  rw [map_mul,finite_dilation,mul_one,finite_diag] at hf
  change (arch _).det.val ∈ Set.Ioo (1/4 : ℝ) 4 at hd
  rw [map_mul arch,arch_diag,map_mul,Units.val_mul,det_dilation] at hd
  have hp := pos_of_mul_pos_left (lt_trans (by norm_num : (0:ℝ) < 1/4) hd.1)
    (by positivity)
  have he : (qReal q).det.val = 1 := by rw [det_qReal,det_one q hp hf]; simp
  rw [he,one_mul] at hd
  have hn : n = 0 := by
    have H := zpow_right_strictMono₀ (show (1:ℝ) < 4 by norm_num)
    have h1 := H.lt_iff_lt.mp (show (4:ℝ)^n < (4:ℝ)^(1:ℤ) by simpa using hd.2)
    have h2 := H.lt_iff_lt.mp (show (4:ℝ)^(-1:ℤ) < (4:ℝ)^n by simpa [one_div] using hd.1)
    omega
  subst n
  obtain ⟨δ,_,rfl⟩ := intersect q hp hf
  have H : dilation 0 = 1 := by simp [dilation]
  simp only [H,mul_one] at h
  have hδ : δ = 1 := by
    ext i j
    have h' := Set.mem_iInter.mp (Set.mem_iInter.mp h i) j
    rw [Set.mem_ofPred,arch_diag,qReal_modRat] at h'
    change (δ i j : ℝ) - (1 : G ℝ) i j ∈ Set.Ioo (-1 : ℝ) 1 at h'
    have ho : (1 : G ℝ) i j = (((1 : SL(2,ℤ)) i j : ℤ) : ℝ) := by
      by_cases e : i = j <;> simp [e]
    rw [ho] at h'
    have ha : -1 < δ i j - (1 : SL(2,ℤ)) i j := by exact_mod_cast h'.1
    have hb : δ i j - (1 : SL(2,ℤ)) i j < 1 := by exact_mod_cast h'.2
    omega
  rw [hδ,H,map_one,map_one,mul_one]

theorem finite_cover (μ : Measure (G A)) [μ.IsHaarMeasure] :
    ∃ S : Set (G A), MeasurableSet S ∧ μ S ≠ ⊤ ∧ ∀ x : G A, ∃ γ : lattice, γ.val * x ∈ S := by
  obtain ⟨S,hm,hf,hc⟩ := adelic_siegel μ
  refine ⟨S,hm,hf,fun x => ?_⟩
  obtain ⟨q,hq⟩ := decomposition x
  let y := diagonal q * x
  have hy : 0 < (arch y).det.val := by rw [show arch y = _ from map_mul _ _ _,arch_diag]; exact hq.2
  obtain ⟨m,hm⟩ := exists_mem_Ico_zpow hy (by norm_num : (1 : ℝ) < 4)
  have hd : (arch (dilation (-m) * y)).det.val ∈ Set.Icc (1:ℝ) 4 := by
    rw [map_mul arch,map_mul,Units.val_mul,det_dilation,zpow_neg]
    have hn : (0:ℝ) < 4^m := by positivity
    rw [Set.mem_Icc,le_inv_mul_iff₀ hn,inv_mul_le_iff₀ hn,mul_one]
    exact ⟨hm.1,by have h := hm.2.le; rw [zpow_add₀ (by norm_num : (4:ℝ) ≠ 0),zpow_one] at h; exact h⟩
  have hk : finitePart (dilation (-m) * y) ∈ K1 := by
    simpa [y,finite_dilation,finite_diag] using hq.1
  obtain ⟨δ,hδ⟩ := hc _ hk hd
  refine ⟨⟨_,lattice.mul_mem (mem_lattice (modRat δ))
    (lattice.mul_mem (dilation_mem (-m)) (mem_lattice q))⟩,?_⟩
  simpa only [mul_assoc] using hδ

theorem fundamental :
    ∃ D : Set (G A), MeasurableSet D ∧ Measure.haar D ≠ ⊤ ∧ Lattice.Section lattice D := by
  obtain ⟨S,hm,hf,hc⟩ := finite_cover Measure.haar
  obtain ⟨D,hD,hs,ht⟩ := Lattice.section_exists lattice _ near_open near_one near_trivial S hm hc
  exact ⟨D,hD,ne_top_of_le_ne_top hf (measure_mono hs),ht⟩

end
end Level23.Adelic.Automorphic
