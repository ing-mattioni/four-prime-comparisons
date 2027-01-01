module
public import Level23.LocalCoefficient

/-! The normalized local coefficient is forced by the local Hecke equation,
the central character and level invariance, with the Weyl cells treated separately at 23. -/
@[expose] public section
open NumberField IsDedekindDomain OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
open Orbit Automorphic
noncomputable section

local instance instPrimePSSpherical (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

structure SphericalData (v : Place) (φ : G (localRing v) → ℂ) : Prop where
  one : φ 1 = 1
  left : ∀ g k, k ∈ levelP v → φ (k*g) = φ g
  right : ∀ g k, k ∈ levelP v → φ (g*k) = φ g
  center : ∀ r g, φ (scalar2 (toPadic v r) * g) = omegaP v r * φ g
  inverse : ∀ g, φ g⁻¹ = conj (φ g)
  hecke : ∀ g, ∑ i : Ixp v, φ (g * primeShift v i) =
    (Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ) * φ g

namespace SphericalData
variable {v : Place} {φ : G (localRing v) → ℂ} (S : SphericalData v φ)
include S

theorem up (n : ℕ) (i : Fin (prime v)) :
    φ (diagN v n * primeShift v (upIndex v i)) = φ (diagN v (n+1)) := by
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
  rw [prime_up,← mul_assoc,he,mul_assoc,S.left _ _ (upper_levelP t ht)]
  rw [diagN,diagN,← scale_mulP,pow_succ,one_mul]

theorem down (n : ℕ) (h : heckeAllowed (prime v) none) :
    φ (diagN v (n+1) * primeShift v ⟨none,h⟩) =
      Classical.character (prime v) * φ (diagN v n) := by
  have hv : v ≠ place23 := by
    intro he
    subst v
    simp [heckeAllowed,prime23] at h
  obtain ⟨k,hk,hk'⟩ := prime_down v h
  have he : diagN v (n+1) * scale 1 (uniformizer v) =
      scalar2 (uniformizer v) * diagN v n := by
    rw [diagN,diagN,scalar2_scaleP,← scale_mulP,← scale_mulP,pow_succ',mul_one,mul_one,one_mul]
  rw [hk',← mul_assoc,S.right _ _ hk,he,← toPadic_localPrime,S.center,omegaP,
    omega_prime,ite_eq_right hv]

theorem first :
    degreeP v * φ (diagN v 1) = (Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ) := by
  have he (i : Ixp v) : φ (primeShift v i) = φ (diagN v 1) := by
    have hm : primeShift v i ∈ localSupport v := by
      rw [local_cover,Set.mem_iUnion]
      refine ⟨i,?_⟩
      change (primeShift v i)⁻¹ * primeShift v i ∈ levelP v
      rw [inv_mul_cancel]
      exact (levelP v).one_mem
    obtain ⟨a,ha,b,hb,h⟩ := DoubleCoset.mem_doubleCoset.mp hm
    change a ∈ levelP v at ha
    change b ∈ levelP v at hb
    rw [h,S.right _ _ hb,S.left _ _ ha,diagN,pow_one]
  have h := S.hecke 1
  simp only [one_mul,S.one,mul_one] at h
  rw [split_sum _ _ (φ (diagN v 1)) (φ (diagN v 1)) (fun _ => he _) (fun _ => he _)] at h
  rw [← h,degreeP,add_mul,ite_mul,zero_mul,one_mul]

theorem on_diag (n : ℕ) : φ (diagN v n) = radial v petersson n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [radial_zero,diagZero,S.one]
  | one =>
    apply mul_left_cancel₀ (show degreeP v ≠ 0 from
      left_ne_zero_of_mul (scale_ne v 1))
    rw [S.first]
    exact (radial_first v petersson).symm
  | more n h k =>
    have H := S.hecke (diagN v (n+1))
    have R := shift_equation v petersson (diagN v (n+1))
    rw [split_sum _ _ (φ (diagN v (n+2))) (Classical.character (prime v) * φ (diagN v n))
      (S.up (n+1)) (S.down n),h,k] at H
    rw [split_sum _ _ (radial v petersson (n+2))
      (Classical.character (prime v) * radial v petersson n)
      (radial_up v petersson (n+1)) (radial_down v petersson n)] at R
    apply mul_left_cancel₀ (show (prime v : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (hpv v).ne_zero)
    exact add_right_cancel (H.trans R.symm)

omit S in
theorem weyl23 {ψ : G (localRing place23) → ℂ} (T : SphericalData place23 ψ)
    (t : (localRing place23)ˣ) : ψ (scale t 1 * weylP place23) = 0 := by
  let k := scale (-1 : (localRing place23)ˣ) 1
  let g := scale t 1 * weylP place23
  have hk : k ∈ levelP place23 := scale_levelP _ (by simp)
  have he : g * k = scalar2 (toPadic place23 (-1)) * (k * g) := by
    have hu : toPadic place23 (-1) = -1 := by
      apply Units.ext
      simp [toPadic]
    rw [hu,scalar2_scaleP]
    unfold g k
    rw [mul_assoc,weylP_scale,← mul_assoc,← scale_mulP,← mul_assoc,← mul_assoc,
      ← scale_mulP,← scale_mulP]
    simp
  have h := T.right g k hk
  rw [he,T.center,T.left _ _ hk,omegaP,omega_ramified,neg_one_mul] at h
  exact CharZero.neg_eq_self_iff.mp h

theorem compare (g : G (localRing v)) : φ g = petersson.localCoeff v g := by
  obtain ⟨r,n,k,l,i,j,h,e⟩ := normalP g
  rw [e,petersson.coeff_normal r n k l i j h,S.right _ _ l.property,mul_assoc,
    S.left _ _ k.property]
  have hD : φ (scale (uniformizer v ^ n) 1) =
      petersson.localCoeff v (scale (uniformizer v ^ n) 1) := S.on_diag n
  cases j
  · cases i <;> simp only [switchP,Bool.false_eq_true,ite_false,ite_true,mul_one,
      S.inverse,S.center,hD]
  obtain rfl := h (Or.inr rfl)
  have he : (scalar2 (toPadic place23 r) * scale (uniformizer place23 ^ n) 1)⁻¹ =
      scalar2 (toPadic place23 r⁻¹) * scale (uniformizer place23 ^ n)⁻¹ 1 := by
    have hu : (scale (uniformizer place23 ^ n) 1)⁻¹ = scale (uniformizer place23 ^ n)⁻¹ 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [scale]
    rw [mul_inv_rev,hu,map_inv,← map_inv,scalar2,Matrix.GeneralLinearGroup.scalar_commute]
  cases i <;> simp only [switchP,Bool.false_eq_true,ite_false,ite_true,he,mul_assoc,
    S.center,S.weyl23,mul_zero]

end SphericalData

theorem spherical_unique (v : Place) (φ : G (localRing v) → ℂ) (h1 : φ 1 = 1)
    (hl : ∀ g k, k ∈ levelP v → φ (k*g) = φ g)
    (hr : ∀ g k, k ∈ levelP v → φ (g*k) = φ g)
    (hc : ∀ r g, φ (scalar2 (toPadic v r) * g) = omegaP v r * φ g)
    (hi : ∀ g, φ g⁻¹ = conj (φ g))
    (he : ∀ g, ∑ i : Ixp v, φ (g * primeShift v i) =
      (Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ) * φ g)
    (g : G (localRing v)) : φ g = finiteAnswer v g := by
  have S : SphericalData v φ := ⟨h1,hl,hr,hc,hi,he⟩
  exact (S.compare g).trans (coefficient_finite v petersson g)

end
end Level23.Adelic.Principal
