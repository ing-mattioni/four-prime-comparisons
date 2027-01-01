module
public import Level23.Class23Basis
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The four small split prime ideals generate the class group. -/
@[expose] public section
open NumberField Module
open scoped nonZeroDivisors Real
namespace Level23.Artin.CubicInduction
noncomputable section

open Ideal NumberField.InfinitePlace

theorem small_rep (C : ClassGroup (𝓞 D)) :
    ∃ I : (Ideal (𝓞 D))⁰, ClassGroup.mk0 I = C ∧ absNorm I.val ≤ 3 := by
  obtain ⟨I, hI, hn⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I, hI, ?_⟩
  have hc := card_add_two_mul_card_eq_rank D
  rw [degree_D] at hc
  rw [degree_D, discr_D] at hn
  have hs : Real.sqrt 23 < 5 := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hc' : nrComplexPlaces D = 0 ∨ nrComplexPlaces D = 1 := by omega
  suffices (absNorm I.val : ℝ) < 4 by exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  rcases hc' with hc'|hc' <;> rw [hc'] at hn <;> norm_num [Nat.factorial] at hn
  · linarith
  · apply lt_of_le_of_lt hn
    rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]

def shortIdeal (n : ℕ) (u : 𝓞 D) := Ideal.span {u, (n : 𝓞 D)}

theorem prod_short (n : ℕ) (hn : n = 2 ∨ n = 3) :
    shortIdeal n w * shortIdeal n (1-w) = Ideal.span {(n : 𝓞 D)} := by
  unfold shortIdeal
  rw [span_pair_mul_span_pair]
  apply le_antisymm
  · rw [span_le]
    have h : w*(1-w) = 6 := by linear_combination -w_eq
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_span_singleton]
    refine ⟨?_, dvd_mul_left _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
    rw [h]
    rcases hn with rfl|rfl
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  · rw [span_singleton_le_iff_mem]
    have e : (n : 𝓞 D) = w*n + n*(1-w) := by ring
    let I := Ideal.span {w*(1-w),w*(n : 𝓞 D),(n : 𝓞 D)*(1-w),(n : 𝓞 D)*(n : 𝓞 D)}
    have ha : w*n ∈ I := Ideal.subset_span (by simp)
    have hb : (n : 𝓞 D)*(1-w) ∈ I := Ideal.subset_span (by simp)
    have hc := I.add_mem ha hb
    rw [← e] at hc
    exact hc

theorem norm_w : Algebra.norm ℤ w = 6 := by simpa using norm_formula 0 1
theorem norm_wbar : Algebra.norm ℤ (1-w) = 6 := by
  simpa [sub_eq_add_neg] using norm_formula 1 (-1)

private theorem norm_short_dvd (n : ℕ) (hn : n = 2 ∨ n = 3)
    {u : 𝓞 D} (hu : Algebra.norm ℤ u = 6) : absNorm (shortIdeal n u) ∣ n := by
  have h := absNorm_span_insert u {(n : 𝓞 D)}
  rw [absNorm_span_natCast, RingOfIntegers.rank, degree_D, hu] at h
  have he : gcd (n^2) (6 : ℤ).natAbs = n := by rcases hn with rfl|rfl <;> decide
  rw [he] at h
  exact h

theorem norm_short (n : ℕ) (hn : n = 2 ∨ n = 3) :
    absNorm (shortIdeal n w) = n ∧ absNorm (shortIdeal n (1-w)) = n := by
  have hd := norm_short_dvd n hn norm_w
  have hd' := norm_short_dvd n hn norm_wbar
  have he := congrArg (Ideal.absNorm) (prod_short n hn)
  rw [map_mul, absNorm_span_natCast, RingOfIntegers.rank, degree_D, sq] at he
  have hp : 0 < n := by omega
  have h := Nat.le_of_dvd hp hd
  have h' := Nat.le_of_dvd hp hd'
  constructor
  · apply h.antisymm
    by_contra! hlt
    exact (ne_of_lt ((Nat.mul_le_mul_left _ h').trans_lt (Nat.mul_lt_mul_of_pos_right hlt hp))) he
  · apply h'.antisymm
    by_contra! hlt
    exact (ne_of_lt ((Nat.mul_le_mul_right _ h).trans_lt (Nat.mul_lt_mul_of_pos_left hlt hp))) he

theorem prod_23_short {u : 𝓞 D} (hu : u * (1-u) = 6) :
    shortIdeal 2 u * shortIdeal 3 u = Ideal.span {u} := by
  unfold shortIdeal
  rw [span_pair_mul_span_pair]
  apply le_antisymm
  · rw [span_le]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_span_singleton]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_left _ _, ⟨1-u, by rw [hu]; norm_num⟩⟩
  · rw [span_singleton_le_iff_mem]
    have e : u = u*(↑(3:ℕ)) - (↑(2:ℕ))*u := by push_cast; ring
    let I := Ideal.span {u*u,u*(↑(3:ℕ)),(↑(2:ℕ))*u,(↑(2:ℕ) : 𝓞 D)*(↑(3:ℕ) : 𝓞 D)}
    have ha : u*(↑(3:ℕ)) ∈ I := Ideal.subset_span (by simp)
    have hb : (↑(2:ℕ))*u ∈ I := Ideal.subset_span (by simp)
    have hc := I.sub_mem ha hb
    rw [← e] at hc
    exact hc

theorem small_classify {I : Ideal (𝓞 D)} {n : ℕ} (hn : n = 2 ∨ n = 3) (hi : I.absNorm = n) :
    I = shortIdeal n w ∨ I = shortIdeal n (1-w) := by
  have hp : (I.absNorm).Prime := by rw [hi]; rcases hn with rfl|rfl <;> decide
  have hpi := isPrime_of_irreducible_absNorm ((Nat.prime_iff.mp hp).irreducible)
  have he := I.absNorm_mem
  rw [hi] at he
  have hi6 : w * (1-w) ∈ I := by
    rw [show w*(1-w) = 6 by linear_combination -w_eq]
    rcases hn with rfl|rfl
    · convert I.mul_mem_left 3 he using 1; norm_num
    · convert I.mul_mem_left 2 he using 1; norm_num
  have h (u : 𝓞 D) (hu : absNorm (shortIdeal n u) = n) (hm : u ∈ I) : I = shortIdeal n u := by
    have hl : shortIdeal n u ≤ I := by simp [shortIdeal, span_le, Set.insert_subset_iff, hm, he]
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hl
    have h' := congrArg Ideal.absNorm hJ
    rw [hu, map_mul, hi] at h'
    have h1 : absNorm J = 1 := by
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (h'.symm.trans (mul_one n).symm)
    rw [absNorm_eq_one_iff.mp h1, Ideal.mul_top] at hJ
    exact hJ.symm
  exact (hpi.mem_or_mem hi6).imp (h _ (norm_short n hn).1) (h _ (norm_short n hn).2)

end
end Level23.Artin.CubicInduction
