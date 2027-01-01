module
public import Level23.UniCellData

/-! A local recurrence for an arbitrary mixed coefficient. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section

local instance instPrimeCellDiag (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

namespace SphericalData
open Orbit (diagN nat_bound diagZero)
variable {v : Place} [Spec v] {φ ψ : G (localRing v) → ℂ} (S : SphericalData v φ)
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

theorem down (n : ℕ) (h : ¬bad v ∨ (none : Option (Fin (prime v))).isSome) :
    φ (diagN v (n+1) * primeShift v ⟨none,h⟩) =
      centre v (uniformizer v) * φ (diagN v n) := by
  have he : diagN v (n+1) * scale 1 (uniformizer v) =
      scalar2 (uniformizer v) * diagN v n := by
    rw [diagN,diagN,scalar2_scaleP,← scale_mulP,← scale_mulP,pow_succ',mul_one,mul_one,one_mul]
  rw [prime_down,he,S.center]

theorem first :
    ((prime v : ℂ) + (if bad v then 0 else 1)) * φ (diagN v 1) =
      (Real.sqrt (prime v) : ℂ) * eigen v * φ 1 := by
  have he (i : Ixp v) : φ (primeShift v i) = φ (diagN v 1) := by
    rcases i with ⟨_|i,hi⟩
    · have hv : ¬bad v := by simpa using hi
      have hw := weyl_good hv
      have hs : scale 1 (uniformizer v) =
          weylP v * scale (uniformizer v) 1 * weylP v := by
        rw [weylP_scale,mul_assoc,weylP_mul_self,mul_one]
      rw [prime_down,hs,S.right _ _ hw,S.left _ _ hw,diagN,pow_one]
    simpa only [diagZero,one_mul,zero_add] using! S.up 0 i
  have h := S.hecke 1
  simp only [one_mul] at h
  rw [split_sum _ _ (φ (diagN v 1)) (φ (diagN v 1)) (fun _ => he _) (fun _ => he _)] at h
  rw [← h,add_mul,ite_mul,zero_mul,one_mul]

theorem step (n : ℕ) :
    (prime v : ℂ) * φ (diagN v (n+2)) +
      (if bad v then 0 else centre v (uniformizer v) * φ (diagN v n)) =
      (Real.sqrt (prime v) : ℂ) * eigen v * φ (diagN v (n+1)) := by
  have h := S.hecke (diagN v (n+1))
  rw [split_sum _ _ _ _ (S.up (n+1)) (S.down n)] at h
  exact h

theorem on_diag (T : SphericalData v ψ) (h : φ 1 = ψ 1) (n : ℕ) :
    φ (diagN v n) = ψ (diagN v n) := by
  have hp := (Rat.HeightOneSpectrum.primesEquiv v).property.pos
  have hn : (prime v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  induction n using Nat.twoStepInduction with
  | zero => rw [diagZero,h]
  | one =>
    have hne : (prime v : ℂ) + (if bad v then 0 else 1) ≠ 0 := by
      split
      · simpa using hn
      · exact_mod_cast (Nat.succ_ne_zero (prime v))
    apply mul_left_cancel₀ hne
    rw [S.first,T.first,h]
  | more n h₁ h₂ =>
    have hh := S.step n
    rw [h₁,h₂] at hh
    exact mul_left_cancel₀ hn (add_right_cancel (hh.trans (T.step n).symm))

theorem real_bad (hv : bad v) (h : φ 1 = 1) (n : ℕ) :
    conj (φ (diagN v n)) = φ (diagN v n) := by
  have ht := Spec.a_bad hv
  have hf (k : ℕ) : (prime v : ℂ) * φ (diagN v (k+1)) =
      (Real.sqrt (prime v) : ℂ) * φ (diagN v k) := by
    cases k with
    | zero => simpa [hv,diagZero,eigen,ht] using S.first
    | succ k => simpa [hv,eigen,ht] using S.step k
  induction n with
  | zero => rw [diagZero,h,map_one]
  | succ k ih =>
    have he := congrArg (conj : ℂ → ℂ) (hf k)
    rw [map_mul,map_natCast,map_mul,Complex.conj_ofReal,ih] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr
      (show (prime v) ≠ 0 from (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero))
      (he.trans (hf k).symm)

end SphericalData
end
end Level23.Adelic.Uniform
