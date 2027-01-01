module
public import Level23.PSTwist
public import Level23.PSComparison
public import Level23.PSFricke

/-! Matrix coefficient of the reversed principal series, computed on all Iwahori cells. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSRev (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

open Orbit Automorphic
namespace Param
variable (P : Param place23)

theorem rev_level (k : M23) (hk : k ∈ levelP place23) :
    P.twist k P.fricke = P.fricke := P.fricke_level k hk

theorem rev_left (g k : M23) (h : k ∈ levelP place23) :
    P.reversedCoeff (k*g) = P.reversedCoeff g := by
  have he := (P.twist k).inner_map_map P.fricke (P.twist g P.fricke)
  rw [P.rev_level k h] at he
  rw [reversedCoeff,twist_mul,he,reversedCoeff]

theorem rev_right (g k : M23) (h : k ∈ levelP place23) :
    P.reversedCoeff (g*k) = P.reversedCoeff g := by
  rw [reversedCoeff,twist_mul,rev_level _ _ h,reversedCoeff]

theorem rev_center (r : (place23.adicCompletion ℚ)ˣ) (g : M23) :
    P.reversedCoeff (scalar2 (toPadic place23 r) * g) = omegaP place23 r * P.reversedCoeff g := by
  rw [reversedCoeff,twist_mul,twist_center,inner_smul_right,reversedCoeff]

theorem rev_weyl (t : (localRing place23)ˣ) :
    P.reversedCoeff (scale t 1 * weylP place23) = 0 := by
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
  have h := P.rev_right g k hk
  rw [he,P.rev_center,P.rev_left _ _ hk,omegaP,omega_ramified,neg_one_mul] at h
  exact CharZero.neg_eq_self_iff.mp h

theorem rev_diagonal (n : ℕ) :
    P.reversedCoeff (diagN place23 n) = petersson.localCoeff place23 (diagN place23 n) := by
  have hc : P.coeff (diagN place23 n) = petersson.localCoeff place23 (diagN place23 n) :=
    (P.coefficient _).trans (coefficient_finite _ _ _).symm
  have hd : petersson.localCoeff place23 (diagN place23 n) = ((Real.sqrt 23 : ℂ)⁻¹)^n :=
    (radial_formula _ _ _).trans (bad_answer _)
  have he (t : (localRing place23)ˣ) (g : M23) :
      P.coeff (scalar2 t * g) = centre place23 t * P.coeff g := by
    have hh := P.coeff_center (fromPadic place23 t) g
    rw [toPadic_fromPadic] at hh
    exact hh
  rw [P.fricke_coeff,fricke_diag,one_mul,W23,affine_diagN,he,map_pow,centre_prime,
    ite_eq_left rfl,one_pow,one_mul,coeff_inv,hc,hd]
  simp

theorem rev_zpow (n : ℤ) :
    P.reversedCoeff (scale (uniformizer place23 ^ n) 1) =
      petersson.localCoeff place23 (scale (uniformizer place23 ^ n) 1) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast,zpow_natCast]
    exact P.rev_diagonal _
  | negSucc m =>
    have he : scale (uniformizer place23 ^ Int.negSucc m) 1 = (diagN place23 (m+1))⁻¹ := by
      rw [show Int.negSucc m = -((m+1 : ℕ) : ℤ) by omega,zpow_neg,zpow_natCast]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagN,scale]
    rw [he,rev_inverse,petersson.coeff_inverse,rev_diagonal]

theorem reversed_explicit (g : M23) : P.reversedCoeff g = finiteAnswer place23 g := by
  obtain ⟨r,n,k,l,w,hg,he⟩ := petersson.coeff_iwahori g
  rw [← coefficient_finite _ petersson,he,hg,P.rev_right _ _ l.property,
    mul_assoc _ _ (if w then _ else _),mul_assoc,P.rev_center,P.rev_left _ _ k.property]
  cases w <;> simp [rev_zpow,rev_weyl]

end Param

end
end Level23.Adelic.Principal
