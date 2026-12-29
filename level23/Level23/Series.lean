module
public import Level23.Theta

@[expose] public section

/-!
# Width one series for the discriminant −23 theta functions

The lattice count argument in `t_series` adapts the second summation in
`hasSum_fCusp_qExpansion` by @chenyangsu in Left to Solve,
`proofs/mo-398280.R1.H4.lean`, Apache-2.0. See LICENSE and NOTICE.
The reindexing lemma passes from the principal subgroup's width 23 to width 1.
-/

open UpperHalfPlane OMA.P_mo_398280_R1_H4
open Function.Periodic (qParam)

namespace Level23

/-- Coefficient of the half-difference of the two binary theta series. -/
noncomputable def b (n : ℕ) : ℂ := ((r1 n : ℂ) - (r2 n : ℂ)) / 2

private theorem width_one {z : ℍ} {s : ℂ} (a : ℕ → ℂ)
    (h : HasSum (fun m : ℕ ↦ (if 23 ∣ m then a (m / 23) else 0) •
      qParam (23 : ℝ) (z : ℂ) ^ m) s) :
    HasSum (fun n : ℕ ↦ a n • qParam (1 : ℝ) (z : ℂ) ^ n) s := by
  let g := fun m : ℕ ↦ (if 23 ∣ m then a (m / 23) else 0) • qParam (23 : ℝ) (z : ℂ) ^ m
  have inj : Function.Injective (fun n : ℕ ↦ 23 * n) := by
    intro x y heq
    change 23 * x = 23 * y at heq
    omega
  have hz : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ 23 * n) → g m = 0 := by
    intro m hm
    have nd : ¬ 23 ∣ m := by
      rintro ⟨k, rfl⟩
      exact hm ⟨k, rfl⟩
    simp [g, nd]
  have h' := (inj.hasSum_iff hz).mpr h
  refine h'.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, g, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left n (by decide : 0 < 23)]
  rw [qParam_23_pow_23_mul]
  have e : qParam (1 : ℝ) (z : ℂ) ^ n =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (n : ℂ)) := by
    unfold qParam
    rw [← Complex.exp_nat_mul, Complex.ofReal_one, div_one, mul_comm]
  rw [e]

/-- The half-difference has an ordinary Fourier series with integral exponents. -/
theorem b_series (z : ℍ) :
    HasSum (fun n : ℕ ↦ b n • qParam (1 : ℝ) (z : ℂ) ^ n) (fFun z) := by
  exact width_one (z := z) b (hasSum_fCusp_qExpansion z)

/-- The second theta function has ordinary coefficients counting representations. -/
theorem t_series (z : ℍ) :
    HasSum (fun n : ℕ ↦ (r2 n : ℂ) • qParam (1 : ℝ) (z : ℂ) ^ n) (Θ2 0 z) := by
  apply width_one (z := z) (fun n ↦ (r2 n : ℂ))
  apply hasSum_fiber_nat (q := fun p ↦ (q2Int p).toNat) (cnt := r2) z
  · refine (hasSum_Θ2 0 z).congr_fun fun p ↦ ?_
    rw [qParam_23_pow_23_mul]
    congr 1
    have hnn := q2Int_nonneg p
    have hcast : (((q2Int p).toNat : ℕ) : ℂ) = ((q2Int p : ℤ) : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]
    unfold Q2 q2Int
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero, sub_zero]
    push_cast
    ring
  · intro n
    let L := (boxList n).filter (fun p ↦ decide (q2Int p = (n : ℤ)))
    have hnd : L.Nodup := (nodup_boxList n).filter _
    refine ⟨L.toFinset, List.toFinset_card_of_nodup hnd, fun p ↦ ?_⟩
    simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hp; omega
    · intro hp
      have hnn := q2Int_nonneg p
      have hq : q2Int p = (n : ℤ) := by omega
      exact ⟨mem_boxList_of_q2 hq, hq⟩

end Level23
