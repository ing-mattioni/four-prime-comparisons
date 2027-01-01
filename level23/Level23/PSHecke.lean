module
public import Level23.PSFixed
public import Level23.LocalFormula

/-! The eigenvalue of the actual local double coset on the standard
section. At 23 there is no last (lower) representative. -/
@[expose] public section
open NumberField OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped Classical
namespace Level23.Adelic.Principal
open Orbit
noncomputable section

local instance instPrimePSHecke (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable {v : Place}

theorem shift_perm (k : Mat v) (hk : k ∈ levelP v) :
    ∃ σ : Equiv.Perm (Ixp v), ∀ i, (primeShift v (σ i))⁻¹ * (k * primeShift v i) ∈ levelP v := by
  have H (i : Ixp v) : ∃ j, (primeShift v j)⁻¹ * (k * primeShift v i) ∈ levelP v := by
    have hm : primeShift v i ∈ localSupport v := by
      rw [local_cover,Set.mem_iUnion]
      refine ⟨i,?_⟩
      change (primeShift v i)⁻¹ * primeShift v i ∈ levelP v
      rw [inv_mul_cancel]
      exact (levelP v).one_mem
    obtain ⟨a,ha,b,hb,h⟩ := DoubleCoset.mem_doubleCoset.mp hm
    have hs : k * primeShift v i ∈ localSupport v := by
      refine DoubleCoset.mem_doubleCoset.mpr ⟨_,(levelP v).mul_mem hk ha,_,hb,?_⟩
      rw [h,mul_assoc,mul_assoc,mul_assoc]
    exact ((local_double v _).mp hs).exists
  choose σ hσ using H
  have hi : Function.Injective σ := by
    intro i j h
    by_contra hn
    have he : (primeShift v i)⁻¹ * primeShift v j ∈ levelP v := by
      have hh := hσ i
      rw [h] at hh
      convert (levelP v).mul_mem ((levelP v).inv_mem hh) (hσ j) using 1
      group
    have hm : primeShift v j ∈ localCoset v j := by
      change (primeShift v j)⁻¹ * primeShift v j ∈ levelP v
      rw [inv_mul_cancel]
      exact (levelP v).one_mem
    exact Set.disjoint_left.mp (local_disjoint v hn) he hm
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi),hσ⟩

namespace Param
variable (P : Param v)

def heckeSection (g : Mat v) := ∑ i : Ixp v, P.standard (g * primeShift v i)

theorem heckeSection_mem : P.heckeSection ∈ P.smooth := by
  have h : (∑ i : Ixp v, (fun g => P.standard (g * primeShift v i))) ∈ P.smooth :=
    P.smooth.sum_mem (fun i _ => P.smooth_trans P.standard_mem _)
  convert h using 1
  funext g
  rw [heckeSection,Finset.sum_apply]

theorem heckeSection_right (g k : Mat v) (hk : k ∈ levelP v) :
    P.heckeSection (g*k) = P.heckeSection g := by
  obtain ⟨σ,hσ⟩ := shift_perm k hk
  unfold heckeSection
  rw [← Equiv.sum_comp σ (fun i => P.standard (g * primeShift v i))]
  apply Finset.sum_congr rfl
  intro i _
  have h := P.standard_right (g * primeShift v (σ i)) _ (hσ i)
  rwa [mul_assoc,mul_inv_cancel_left,← mul_assoc] at h

theorem hecke_upper (i : Fin (prime v)) :
    P.standard (primeShift v (upIndex v i)) = P.first (uniformizer v) / sqrtP v := by
  have hb : (upper (-(i.val : localRing v))) 1 0 = 0 := by simp [upper]
  have hu : P.factor (upper (-(i.val : localRing v))) = 1 := by
    simp [factor,upper,evalChar]
  rw [prime_up,P.standard_left _ hb,hu,one_mul,
    ← mul_one (scale (uniformizer v) 1),P.standard_cell (by simp [scale]) (levelP v).one_mem]
  simp [factor_scale,sqrtP,uniformizer_val,Padic.norm_p,Real.sqrt_inv,div_eq_mul_inv]

theorem hecke_lower (h : heckeAllowed (prime v) none) :
    P.standard (primeShift v ⟨none,h⟩) = P.second (uniformizer v) * sqrtP v := by
  obtain ⟨k,hk,hk'⟩ := prime_down v h
  rw [hk',P.standard_cell (by simp [scale]) hk]
  simp [factor_scale,sqrtP,uniformizer_val,Padic.norm_p,Real.sqrt_inv]

theorem heckeSection_one : P.heckeSection 1 =
    (Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ) := by
  simp only [heckeSection,one_mul]
  rw [split_sum _ _ (P.first (uniformizer v) / sqrtP v)
    (P.second (uniformizer v) * sqrtP v) P.hecke_upper P.hecke_lower,← P.trace]
  change ((prime v : ℂ) * _ + _) = sqrtP v * _
  have hn : sqrtP v ≠ 0 := by
    intro he
    have hh := sqrtP_sq v
    rw [he,zero_pow (by decide)] at hh
    exact (Nat.cast_ne_zero.mpr (hpv v).ne_zero) hh.symm
  rw [← sqrtP_sq]
  split <;> field_simp
  ring

theorem hecke (g : Mat v) :
    ∑ i : Ixp v, P.standard (g * primeShift v i) =
      (Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ) * P.standard g := by
  change P.heckeSection g = _
  rw [P.fixed_unique _ P.heckeSection_mem P.heckeSection_right,P.heckeSection_one]

end Param
end
end Level23.Adelic.Principal
