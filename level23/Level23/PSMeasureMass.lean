module
public import Level23.PSMeasureInvariant
public import Level23.PSNorm

/-! The exact mass of the distinguished principal-series section. -/
@[expose] public section
open NumberField MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Classical ENNReal ComplexConjugate
namespace Level23.Adelic.Principal
open Orbit
noncomputable section

local instance instPrimePSMeasureInvariant (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩


variable (v : Place)

theorem iw_mass :
    ((prime v : ℂ) + 1) * iwIntegral v (fun _ => 1) = 1 := by
  let f : Mat v → ℂ := fun _ => 1
  have hc : Continuous f := continuous_const
  have hi (i : Labels v) : IntegrableOn f (cell v i) (haarK v) :=
    hc.continuousOn.integrableOn_compact (cell_compact v i)
  have he : avgK v f = 1 := avg_one v
  rw [avgK,cells_cover,integral_iUnion_fintype (fun i => (cell_open v i).measurableSet)
    (cell_disjoint v) hi] at he
  simp_rw [cell_int] at he
  simpa [f,Labels,Residue] using he

variable {v}

theorem ints_diag {b : Mat v} (h : b 1 0 = 0) (k : b ∈ ints v) (i : Fin 2) :
    ‖b i i‖ = 1 := by
  change integralP _ _ at k
  refine le_antisymm (k.1 _ _) ?_
  have he := tri_diag h (tri_inv h) i
  rw [mul_inv_cancel,show (1 : Mat v) i i = 1 by simp] at he
  calc
    1 = ‖b i i * b⁻¹ i i‖ := by rw [← he,norm_one]
    _ ≤ ‖b i i‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (k.2 i i)

theorem iw_bottom {k : Mat v} (hk : k ∈ iw v) : ‖k 1 0‖ < ‖k 1 1‖ := by
  obtain ⟨hg,h⟩ := (iw_iff v k).mp hk
  change integralP v k at hg
  by_contra! h'
  have hm := congrArg (fun x : Mat v => x 1 1) (mul_inv_cancel k)
  simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,Units.val_one,Matrix.one_apply_eq] at hm
  have hn := Padic.nonarchimedean (k 1 0 * k⁻¹ 0 1) (k 1 1 * k⁻¹ 1 1)
  rw [hm,norm_one,norm_mul,norm_mul] at hn
  exact (not_lt.mpr hn) (max_lt
    ((mul_le_of_le_one_right (norm_nonneg _) (hg.2 _ _)).trans_lt h)
    ((mul_le_of_le_one_right (norm_nonneg _) (hg.2 _ _)).trans_lt (h'.trans_lt h)))

namespace Param

theorem standard_norm_iw (P : Param v) (k : Mat v) (hk : k ∈ iw v) :
    conj (P.standard k) * P.standard k = 1 := by
  obtain ⟨b,l,hb,hl,rfl⟩ := lower_cell k (iw_bottom hk)
  have hm := ((iw_iff _ _).mp hk).1
  have hi := ((ints v).mul_mem_cancel_right (level_le_ints v hl)).mp hm
  rw [P.standard_cell hb hl,P.factor_sq hb,ints_diag hb hi,ints_diag hb hi]
  simp

theorem standard_weyl_iw (P : Param place23) (k : Mat place23) (hk : k ∈ iw place23) :
    P.standard (weylP place23 * k) = 0 := by
  have ht : ‖(weylP place23 * k) 1 1‖ ≤ ‖(weylP place23 * k) 1 0‖ := by
    obtain ⟨h,hc⟩ := (iw_iff _ _).mp hk
    change integralP place23 k at h
    have ha : 1 ≤ ‖k 0 0‖ := by
      by_contra! hh
      have hm := congrArg (fun x : Mat place23 => x 0 0) (inv_mul_cancel k)
      simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,Units.val_one,Matrix.one_apply_eq] at hm
      have hn := Padic.nonarchimedean (k⁻¹ 0 0 * k 0 0) (k⁻¹ 0 1 * k 1 0)
      rw [hm,norm_one,norm_mul,norm_mul] at hn
      exact (not_lt.mpr hn) (max_lt
        ((mul_le_of_le_one_left (norm_nonneg _) (h.2 _ _)).trans_lt hh)
        ((mul_le_of_le_one_left (norm_nonneg _) (h.2 _ _)).trans_lt hc))
    simpa [weylP,Matrix.mul_apply,Fin.sum_univ_two] using (h.1 0 1).trans ha
  obtain ⟨b,l,hb,hl,he⟩ := upper_cell _ ht
  rw [he,P.standard_right _ _ hl,P.standard_left b hb,P.standard_weyl,mul_zero]

theorem standard_mass (P : Param v) :
    avgK v (fun k => conj (P.standard k) * P.standard k) =
      if v = place23 then (24 : ℂ)⁻¹ else 1 := by
  by_cases hv : v = place23
  · subst v
    rw [ite_eq_left rfl]
    have hc := P.standard_mem.1.continuous
    have hh := P.pair_density ⟨P.standard,P.standard_mem⟩ ⟨P.standard,P.standard_mem⟩
    rw [avg_iw place23 (fun k => conj (P.standard k) * P.standard k) (hc.star.mul hc) hh]
    have hi : iwIntegral place23 (fun k => conj (P.standard k) * P.standard k) =
        iwIntegral place23 (fun _ => 1) :=
      setIntegral_congr_fun (iw_open _).measurableSet (fun k hk => P.standard_norm_iw k hk)
    have hw : iwIntegral place23 (fun k => conj (P.standard (weylP place23 * k)) *
        P.standard (weylP place23 * k)) = iwIntegral place23 (fun _ => 0) := by
      apply setIntegral_congr_fun (iw_open _).measurableSet
      intro k hk
      simp only [P.standard_weyl_iw _ hk,mul_zero]
    rw [hi,hw,show iwIntegral place23 (fun _ => 0) = 0 by simp [iwIntegral],mul_zero,add_zero]
    have hm := iw_mass place23
    rw [show (prime place23 : ℂ) + 1 = 24 by rw [prime23]; norm_num] at hm
    exact eq_inv_of_mul_eq_one_right hm
  rw [ite_eq_right hv,← avg_one v]
  apply setIntegral_congr_fun (ints_open v).measurableSet
  intro k hk
  have he := P.standard_right 1 k ((levelP_away hv k).mpr hk)
  rw [one_mul,P.standard_one] at he
  simp [he]

end Param

end
end Level23.Adelic.Principal
