module
public import Level23.CellProjProduct

/-! Recover the individual degree multiplicities from the point counts.
The extensions of degree at most N suffice for every multiplicity through N. -/
@[expose] public section
open PowerSeries
namespace Level23.Projective
noncomputable section

theorem zeta_injective {c d : ℕ → ℕ} (h : localZeta c = localZeta d)
    (k : ℕ) (hk : 0 < k) : c k = d k := by
  have hn := left_ne_zero_of_mul (show localZeta d * (localZeta d)⁻¹ ≠ 0 by
    rw [(inverse_denominator d).zeta]; exact one_ne_zero)
  have he := congrArg (fun z : ℂ⟦X⟧ => d⁄dX z) h
  rw [localZeta_diff,localZeta_diff,h] at he
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hn' := congrArg (coeff n) (mul_left_cancel₀ hn he)
  rw [logSeries_derivative,logSeries_derivative] at hn'
  exact_mod_cast hn'

def mass (s : Multiset ℕ) (k : ℕ) : ℕ :=
  (s.map (fun d => if d ∣ k then d else 0)).sum

def weight (s : Multiset ℕ) (k d : ℕ) : ℕ :=
  s.count d * (if d ∣ k then d else 0)

theorem mass_sum (s : Multiset ℕ) (k : ℕ) (hk : 0 < k) :
    mass s k = ∑ d ∈ Finset.range (k+1), weight s k d := by
  induction s using Multiset.induction_on with
  | empty => simp [mass,weight]
  | cons a s ih =>
    rw [mass,Multiset.map_cons,Multiset.sum_cons,← mass,ih,add_comm]
    have hw (d : ℕ) : weight (a ::ₘ s) k d =
        weight s k d + if d = a then (if d ∣ k then d else 0) else 0 := by
      rw [weight,weight,Multiset.count_cons,add_mul]
      split <;> simp
    simp_rw [hw]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
    by_cases h : a ∣ k
    · simp [h,Finset.mem_range,Nat.lt_succ_of_le (Nat.le_of_dvd hk h)]
    · simp [h]

theorem recover_multiplicity {s t : Multiset ℕ} (N : ℕ)
    (h : ∀ k, 0 < k → k ≤ N → mass s k = mass t k) (d : ℕ) (hd : 0 < d) (hle : d ≤ N) :
    s.count d = t.count d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have he := h d hd hle
    rw [mass_sum s d hd,mass_sum t d hd,Finset.sum_range_succ,Finset.sum_range_succ] at he
    have hu : ∑ i ∈ Finset.range d, weight s d i = ∑ i ∈ Finset.range d, weight t d i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hl := Finset.mem_range.mp hi
      by_cases hz : 0 < i
      · rw [weight,weight,ih i hl hz (hl.le.trans hle)]
      · simp [weight,show i = 0 by omega]
    rw [hu] at he
    have hw := Nat.add_left_cancel he
    simp only [weight,dvd_refl,ite_true] at hw
    exact Nat.eq_of_mul_eq_mul_right hd hw

theorem recover_multiset {s t : Multiset ℕ} (N : ℕ)
    (hs : ∀ d ∈ s, 0 < d ∧ d ≤ N) (ht : ∀ d ∈ t, 0 < d ∧ d ≤ N)
    (h : ∀ k, 0 < k → k ≤ N → mass s k = mass t k) : s = t := by
  ext d
  by_cases hd : 0 < d ∧ d ≤ N
  · exact recover_multiplicity N h d hd.1 hd.2
  · rw [Multiset.count_eq_zero_of_notMem (mt (hs d) hd),
      Multiset.count_eq_zero_of_notMem (mt (ht d) hd)]

end
end Level23.Projective
