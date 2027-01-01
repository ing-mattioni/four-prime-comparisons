module
public import Level23.HZeroAdic

/-! Test the entire-numerator convention of the conditional comparison on
both actual constituents, including the two poles of the completed zeta. -/
@[expose] public section
open Complex Topology Filter
open scoped ComplexConjugate
namespace Level23.LineB
noncomputable section
open Reciprocity

def invEuler (D : Factors) (p : Nat.Primes) (s : ℂ) :=
  (D.poly p).eval ((p.val : ℂ)^(-s))

def xiLine (s : ℂ) := s * (s-1) * completedRiemannZeta₀ s + 1

theorem xiLine_values : xiLine 0 = 1 ∧ xiLine 1 = 1 := by simp [xiLine]

theorem xiLine_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xiLine s = s * (s-1) * completedRiemannZeta s := by
  rw [xiLine,completedRiemannZeta_eq,show 1 - s = -(s-1) by ring]
  field_simp [sub_ne_zero.mpr h1]
  ring

theorem xiLine_reflection (s : ℂ) : xiLine s = conj (xiLine (1 - conj s)) := by
  have hc := completedRiemannZeta_conj s
  rw [completedRiemannZeta_eq,completedRiemannZeta_eq s] at hc
  simp only [map_sub,map_div₀,map_one] at hc
  have he : completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) :=
    sub_left_inj.mp (sub_left_inj.mp hc)
  rw [xiLine,xiLine,completedRiemannZeta₀_one_sub,he]
  simp
  ring

theorem completed_line :
    Completed (invEuler (oneFactors 1)) {0} {0} 1 1 xiLine := by
  refine ⟨by simp,zero_lt_one,norm_one,?_,fun s => by rw [one_mul]; exact xiLine_reflection s,?_⟩
  · have := differentiable_completedZeta₀
    unfold xiLine
    fun_prop
  · intro s hs
    have h0 : s ≠ 0 := by intro h; norm_num [h] at hs
    have h1 : s ≠ 1 := by intro h; simp [h] at hs
    have hg := Gammaℝ_ne_zero_of_re_pos (lt_trans zero_lt_one hs)
    have h := one_continues.product s hs
    change HasProd ((oneFactors 1).localValue s) _
    convert h using 1
    rw [xiLine_eq h0 h1,one_continues.completion s hs]
    simp [oneFactors]
    field_simp [sub_ne_zero.mpr h1]

theorem completed_plane (P : Family) (σ : Adelic.Place → Bool) :
    Completed (invEuler (twoFactors P σ)) {0,1} 0 23 1 Artin.completed := by
  refine ⟨by simp,by norm_num,norm_one,Artin.completed_entire,?_,?_⟩
  · intro s
    rw [one_mul]
    exact Classical.functional s
  · intro s hs
    have h := (two_continues P σ).product s hs
    change HasProd ((twoFactors P σ).localValue s) _
    convert h using 1
    rw [show ({0,1} : Multiset ℂ) = 0 ::ₘ {1} from rfl]
    simp only [Multiset.map_cons,Multiset.map_singleton,Multiset.prod_cons,Multiset.prod_singleton,
      Multiset.map_zero,Multiset.prod_zero,add_zero,ofReal_ofNat,mul_one]
    rw [← Classical.quotient hs]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem recover_line : normal (unpolar xiLine 1) = normal completedRiemannZeta := by
  apply normal_unique (unpolar_meromorphic completed_line.2.2.2.1 1)
    completed_zeta_meromorphic (b := 1)
  intro s hs
  have h0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have h1 : s ≠ 1 := by intro h; simp [h] at hs
  rw [unpolar,pow_one,xiLine_eq h0 h1]
  field_simp [sub_ne_zero.mpr h1]

theorem recover_plane : normal (unpolar Artin.completed 0) = Artin.completed := by
  rw [show unpolar Artin.completed 0 = Artin.completed by funext s; simp [unpolar]]
  exact normal_entire Artin.completed_entire

end
end Level23.LineB
