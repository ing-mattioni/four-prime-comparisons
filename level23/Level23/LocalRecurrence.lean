module
public import Level23.LocalRadial
public import Level23.LocalMatrices

/-! Cartan recurrence. The initial condition counts p+1 neighbors away
from 23 and only the p upper representatives at 23. -/
@[expose] public section
open NumberField OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped Classical
namespace Level23.Adelic.Orbit
open Automorphic
noncomputable section

variable (v : Place) (B : Automorphic.Form)
local instance (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

theorem nat_bound (a : ℕ) : ‖(a : localRing v)‖ ≤ 1 := by
  simpa using (Padic.norm_int_le_one (p := prime v) (a : ℤ))

theorem radial_up (n : ℕ) (i : Fin (prime v)) :
    B.localCoeff v (diagN v n * primeShift v (upIndex v i)) = radial v B (n+1) := by
  let t := (prime v : localRing v)^n * (-(i.val : localRing v))
  have ht : ‖t‖ ≤ 1 := by
    unfold t
    rw [norm_mul,norm_neg,norm_pow]
    refine (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (nat_bound _ _))
      (norm_nonneg _)).trans ?_
    rw [one_mul]
    exact nat_bound _ _
  have he : diagN v n * upper (-(i.val : localRing v)) = upper t * diagN v n := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [diagN,upper,scale,Matrix.mul_apply,Fin.sum_univ_two,uniformizer_val,t]
  rw [prime_up,← mul_assoc,he,mul_assoc,B.coeff_left _ _ _ (upper_levelP t ht)]
  rw [radial,diagN,diagN,← scale_mulP,pow_succ,one_mul]

theorem radial_first :
    ((prime v : ℂ) + if v = place23 then 0 else 1) * radial v B 1 =
      (Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ) := by
  have he (i : Ixp v) : B.localCoeff v (primeShift v i) = radial v B 1 := by
    have hm : primeShift v i ∈ localSupport v := by
      rw [local_cover,Set.mem_iUnion]
      refine ⟨i,?_⟩
      change (primeShift v i)⁻¹ * primeShift v i ∈ levelP v
      rw [inv_mul_cancel]
      exact (levelP v).one_mem
    obtain ⟨a,ha,b,hb,h⟩ := DoubleCoset.mem_doubleCoset.mp hm
    change a ∈ levelP v at ha
    change b ∈ levelP v at hb
    rw [h,B.coeff_right _ _ _ hb,B.coeff_left _ _ _ ha,radial,diagN,pow_one]
  have h := shift_equation v B 1
  simp only [one_mul,B.local_one _ _ (levelP v).one_mem,mul_one] at h
  rw [split_sum _ _ (radial v B 1) (radial v B 1) (fun _ => he _) (fun _ => he _)] at h
  rw [← h,add_mul,ite_mul,zero_mul,one_mul]

theorem radial_down (n : ℕ) (h : heckeAllowed (prime v) none) :
    B.localCoeff v (diagN v (n+1) * primeShift v ⟨none,h⟩) =
      Classical.character (prime v) * radial v B n := by
  have hv : v ≠ place23 := by
    intro he
    subst v
    simp [heckeAllowed,prime23] at h
  obtain ⟨k,hk,hk'⟩ := prime_down v h
  have he : diagN v (n+1) * scale 1 (uniformizer v) =
      scalar2 (uniformizer v) * diagN v n := by
    rw [diagN,diagN,scalar2_scaleP,← scale_mulP,← scale_mulP,pow_succ',mul_one,mul_one,one_mul]
  rw [hk',← mul_assoc,B.coeff_right _ _ _ hk,he,B.coeff_prime,ite_eq_right hv,radial]

theorem radial_step (n : ℕ) :
    (prime v : ℂ) * radial v B (n+2) + Classical.character (prime v) * radial v B n =
      (Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ) * radial v B (n+1) := by
  have h := shift_equation v B (diagN v (n+1))
  rw [split_sum _ _ (radial v B (n+2)) (Classical.character (prime v) * radial v B n)
    (radial_up v B (n+1)) (radial_down v B n)] at h
  by_cases hv : v = place23
  · have hh : Classical.character (prime v) = 0 := by
      rw [hv,prime23]
      change (chi23Val ((23 : ℕ) : ZMod 23) : ℂ) = _
      rw [show chi23Val ((23 : ℕ) : ZMod 23) = 0 by decide,Int.cast_zero]
    rw [ite_eq_left hv] at h
    rwa [hh,zero_mul]
  rw [ite_eq_right hv] at h
  exact h

end
end Level23.Adelic.Orbit
