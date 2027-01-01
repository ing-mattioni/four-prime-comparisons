module
public import Level23.CellPolesBase

/-! Polar divisor of the shifted product. Exact orders at all integral
points, and exclusion of every other pole in the complex plane. -/
@[expose] public section
open NumberField Complex Filter Topology
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split Reciprocity
variable {m : Parameter} (h : System m)

theorem order_shifts {f : ℂ → ℂ} (hf : Meromorphic f) (r : ℕ) (s : ℂ) :
    meromorphicOrderAt (shifts r f) s =
      ∑ j ∈ Finset.range (r+1), meromorphicOrderAt f (s-j) := by
  have ht (i : ℕ) (_ : i ∈ Finset.range (r+1)) :
      MeromorphicAt (fun z : ℂ => f (z-i)) s :=
    meromorphicAt_fun_comp_sub_const_iff_meromorphicAt.mpr (hf _)
  unfold shifts
  rw [meromorphicOrderAt_fun_prod ht]
  exact Finset.sum_congr rfl fun _ _ =>
    meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt

include h

theorem completed_order_integer (n : ℕ) (hn : 1 < n) :
    meromorphicOrderAt (splittingCompleted m) n = 0 := by
  apply (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero ((splitting_continues h).completed _)).mp
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1 : (n : ℂ) ≠ 1 := by exact_mod_cast hn.ne'
  exact ⟨_,completed_pos_integer h n hn,
    (completed_continuous h h0 h1).tendsto.mono_left nhdsWithin_le_nhds⟩

theorem completed_order_diff (i j : ℕ) :
    meromorphicOrderAt (splittingCompleted m) ((i : ℂ)-j) =
      (if i = j then ((-1 : ℤ) : WithTop ℤ) else 0) +
      (if i = j+1 then ((-1 : ℤ) : WithTop ℤ) else 0) := by
  split_ifs with he hf hf
  · omega
  · rw [he,sub_self,completed_order_reflect h,sub_zero,add_zero,completed_order_one h]
  · rw [hf,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,zero_add,completed_order_one h]
  rw [zero_add]
  by_cases hij : i < j
  · rw [completed_order_reflect h,
      show 1 - ((i : ℂ)-j) = ((j+1-i : ℕ) : ℂ) by
        rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]; ring]
    exact completed_order_integer h _ (by omega)
  rw [← Nat.cast_sub (by omega)]
  exact completed_order_integer h _ (by omega)

theorem shifts_order (r i : ℕ) :
    meromorphicOrderAt (shifts r (splittingCompleted m)) i =
      if i = 0 ∨ i = r+1 then ((-1 : ℤ) : WithTop ℤ)
      else if i ≤ r then ((-2 : ℤ) : WithTop ℤ) else 0 := by
  rw [order_shifts (splitting_continues h).completed]
  simp only [completed_order_diff h,Finset.sum_add_distrib]
  cases i with
  | zero => simp
  | succ i =>
    simp only [Nat.succ_ne_zero,false_or,Nat.succ.injEq,Finset.sum_ite_eq,Finset.mem_range]
    split_ifs <;> try omega
    all_goals first | exact zero_add _ | exact rfl

theorem shifts_regular (r : ℕ) (s : ℂ) (hs : ∀ i : ℕ, i ≤ r+1 → s ≠ i) :
    0 ≤ meromorphicOrderAt (shifts r (splittingCompleted m)) s := by
  rw [order_shifts (splitting_continues h).completed]
  apply Finset.sum_nonneg
  intro j hj
  rw [Finset.mem_range] at hj
  have h0 : s - j ≠ 0 := sub_ne_zero.mpr (hs j (by omega))
  have h1 : s - j ≠ 1 := by
    intro he
    apply hs (j+1) (by omega)
    rw [Nat.cast_add,Nat.cast_one,add_comm]
    exact sub_eq_iff_eq_add.mp he
  exact (tendsto_nhds_iff_meromorphicOrderAt_nonneg ((splitting_continues h).completed _)).mp
    ⟨_,(completed_continuous h h0 h1).tendsto.mono_left nhdsWithin_le_nhds⟩

end
end Level23.Cell
