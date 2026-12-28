import Isolated.Euler

/-! # The polynomial determines the spectrum at fixed rank

A zero eigenvalue makes a trivial Euler factor. The coefficient at the
specified rank detects its presence, including in singular parameters. -/

noncomputable section
namespace Isolated.Parameter
open Euler Polynomial

private theorem above (l : List ℂ) (i : ℕ) (h : l.length < i) :
    (poly l).coeff i = 0 := by
  induction l generalizing i with
  | nil => simp [poly, coeff_one]; exact Nat.ne_of_gt h
  | cons a l ih =>
    rw [List.length_cons] at h
    obtain ⟨j,rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
    rw [poly, cons_succ, ih _ (by omega), ih _ (by omega), mul_zero, sub_zero]

private theorem at_rank (l : List ℂ) : (poly l).coeff l.length = 0 ↔ (0 : ℂ) ∈ l := by
  induction l with
  | nil => simp [poly]
  | cons a l ih =>
    rw [List.length_cons, poly, cons_succ, above l _ (by omega)]
    simp [mul_eq_zero, ih, eq_comm (a := a) (b := 0)]

private theorem at_inverse (l : List ℂ) (a : ℂ) (ha : a ≠ 0) :
    (poly l).eval a⁻¹ = 0 ↔ a ∈ l := by
  induction l with
  | nil => simp [poly]
  | cons b l ih =>
    simp only [poly, Euler.factor, eval_mul, eval_sub, eval_one, eval_C, eval_X,
      mul_eq_zero, ih, List.mem_cons]
    rw [sub_eq_zero, ← div_eq_mul_inv, eq_div_iff ha, one_mul]

private theorem perm_poly {l r : List ℂ} (h : l.Perm r) : poly l = poly r := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [poly,poly,ih]
  | swap a b l => simp only [poly, Euler.factor]; ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- At fixed rank, Euler polynomial equality is precisely equality of the
unordered lists of eigenvalues with multiplicity. -/
theorem iff_perm (l r : List ℂ) (h : l.length = r.length) :
    poly l = poly r ↔ l.Perm r := by
  classical
  refine ⟨?_,perm_poly⟩
  intro hp
  induction l generalizing r with
  | nil =>
    have : r = [] := List.length_eq_zero_iff.mp h.symm
    rw [this]
  | cons a l ih =>
    have ha : a ∈ r := by
      by_cases h0 : a = 0
      · subst a
        rw [← at_rank, ← h, ← hp, at_rank]
        simp
      · rw [← at_inverse r a h0, ← hp, at_inverse _ a h0]
        simp
    have H := List.perm_cons_erase ha
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨ha, ih _ ?_ ?_⟩
    · have h' := h.trans H.length_eq
      simpa using h'
    · have eq := hp.trans (perm_poly H)
      rw [poly,poly,Euler.factor,Euler.factor] at eq
      apply mul_left_cancel₀ _ eq
      intro hn
      have hh := congrArg (fun P : ℂ[X] => P.eval 0) hn
      simp at hh

end Isolated.Parameter
