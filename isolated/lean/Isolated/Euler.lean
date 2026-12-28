import Isolated.Two
import Isolated.SingleFive
import Mathlib.Data.Complex.Basic

/-!
# From power traces to coefficients of the actual Euler polynomial

A list records eigenvalues with repetition. The convention for the local
polynomial is ∏ (1 − αX). We prove a triangular form of Newton's identities
so the finite comparison is usable directly on polynomial coefficients.
-/

noncomputable section
namespace Isolated.Euler
open Polynomial Finset

def factor (b : ℂ) (P : ℂ[X]) : ℂ[X] := (1-C b*X)*P

def poly : List ℂ → ℂ[X]
  | [] => 1
  | b::l => factor b (poly l)

def tr : List ℂ → ℕ → ℂ
  | [], _ => 0
  | b::l, k => b^k + tr l k

@[simp] theorem cons_zero (b : ℂ) (P : ℂ[X]) :
    (factor b P).coeff 0 = P.coeff 0 := by
  simp [factor,sub_mul,mul_assoc]

@[simp] theorem cons_succ (b : ℂ) (P : ℂ[X]) (k : ℕ) :
    (factor b P).coeff (k+1) = P.coeff (k+1) - b*P.coeff k := by
  simp [factor,sub_mul,mul_assoc,coeff_X_mul]

@[simp] theorem constant (l : List ℂ) : (poly l).coeff 0 = 1 := by
  induction l <;> simp_all [poly]

private def conv (P : ℂ[X]) (a : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ range n, P.coeff i * a (n-i)

private theorem conv_factor (b : ℂ) (P : ℂ[X]) (a : ℕ → ℂ) (n : ℕ) :
    conv (factor b P) a (n+1) = conv P a (n+1) - b * conv P a n := by
  unfold conv
  rw [sum_range_succ', sum_range_succ' (fun i => P.coeff i * a (n+1-i))]
  simp only [cons_zero,cons_succ,Nat.add_sub_add_right,sub_mul,sum_sub_distrib,
    mul_assoc,mul_sum]
  ring

private theorem telescoping (b : ℂ) (P : ℂ[X]) (n : ℕ) :
    conv (factor b P) (fun k => b^k) (n+1) = b * P.coeff n := by
  rw [conv_factor]
  unfold conv
  rw [sum_range_succ, Nat.add_sub_cancel_left]; dsimp only; rw [pow_one, mul_sum]
  have h : (∑ i ∈ range n, P.coeff i * b^(n+1-i)) =
      ∑ i ∈ range n, b*(P.coeff i * b^(n-i)) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show n+1-i = n-i+1 by omega, pow_succ]; ring
  rw [h]; ring

/-- A version of Newton's identities with the signs absorbed into poly. -/
theorem newton (l : List ℂ) (n : ℕ) :
    ∑ i ∈ range n, (poly l).coeff i * tr l (n-i) = -(n:ℂ) * (poly l).coeff n := by
  change conv (poly l) (tr l) n = _
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => simp [conv]
    | succ n => simp [conv,poly,tr,coeff_one]
  | cons b l ih =>
    cases n with
    | zero => simp [conv]
    | succ n =>
      have h : conv (poly (b::l)) (tr (b::l)) (n+1) =
          conv (factor b (poly l)) (fun k => b^k) (n+1) +
          conv (factor b (poly l)) (tr l) (n+1) := by
        simp only [poly,conv,tr,mul_add,sum_add_distrib]
      rw [h, telescoping, conv_factor, ih, ih, poly, cons_succ]
      push_cast; ring

/-- Equality through degree n is equivalent to equality of traces of powers
1 through n. This includes the case of missing coefficients beyond the rank. -/
theorem prefix_iff (l r : List ℂ) (n : ℕ) :
    (∀ i ≤ n, (poly l).coeff i = (poly r).coeff i) ↔
      ∀ i, 1 ≤ i → i ≤ n → tr l i = tr r i := by
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hin
      obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
      have eq := newton l (k+1)
      rw [h _ hin, ← newton r (k+1), sum_range_succ', sum_range_succ'] at eq
      have rest : (∑ j ∈ range k, (poly l).coeff (j+1) * tr l (k+1-(j+1))) =
          ∑ j ∈ range k, (poly r).coeff (j+1) * tr r (k+1-(j+1)) := by
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        rw [h _ (by omega : j+1 ≤ n), ih _ (by omega : k+1-(j+1) < k+1)
          (by omega) (by omega)]
      rw [rest, constant, constant, one_mul, one_mul, Nat.sub_zero] at eq
      exact add_left_cancel eq
  · intro h i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hin
      by_cases hz : i = 0
      · simp [hz]
      apply mul_left_cancel₀ (neg_ne_zero.mpr (by exact_mod_cast hz : (i:ℂ) ≠ 0))
      rw [← newton, ← newton]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [ih j this (by omega),h (i-j) (by omega) (by omega)]

/-- A common nonzero scalar accounts for the determinant normalization. -/
def represents (l : List ℂ) (b : ℂ) (t : ℤ → ℝ) :=
  ∀ n : ℕ, 1 ≤ n → tr l n = b^n * (t n : ℂ)

theorem coeff_iff {l r : List ℂ} {b : ℂ} (hb : b ≠ 0)
    {t u : ℤ → ℝ} (hl : represents l b t) (hr : represents r b u) (n : ℕ) :
    (∀ i ≤ n, (poly l).coeff i = (poly r).coeff i) ↔
      ∀ i : ℤ, 1 ≤ i → i ≤ n → t i = u i := by
  rw [prefix_iff]
  constructor
  · intro h i hi hi'
    have h₀ := h i.toNat (by omega) (by omega)
    rw [hl _ (by omega), hr _ (by omega), mul_right_inj' (pow_ne_zero _ hb),
      Complex.ofReal_inj, Int.toNat_of_nonneg (by omega)] at h₀
    exact h₀
  · intro h i hi hi'
    rw [hl _ hi, hr _ hi, h i (by omega) (by omega)]

theorem poly_eq {l r : List ℂ} {b : ℂ} {t u : ℤ → ℝ}
    (hl : represents l b t) (hr : represents r b u)
    (h : ∀ i : ℤ, 1 ≤ i → t i = u i) : poly l = poly r := by
  ext i
  apply (prefix_iff l r i).mpr _ i le_rfl
  intro j hj _
  rw [hl _ hj, hr _ hj, h j (by omega)]

/-- A finite initial segment of the Euler polynomial certifies every
coefficient for a same-parity direct sum and its diagonal candidate. -/
theorem sum_euler {ι : Type*} (s : Finset ι) (d : ι → ℕ) {e : ℕ}
    (he : ∀ i ∈ s, d i%2 = e) (x : ℝ)
    {l r : List ℂ} {b : ℂ} (hb : b ≠ 0)
    (hl : represents l b (fun j => ∑ i ∈ s, p (c x j) (d i)))
    (hr : represents r b (fun j => ∑ i ∈ s, cand (c x j) (d i))) :
    (∀ i ≤ bound e, (poly l).coeff i = (poly r).coeff i) ↔ poly l = poly r := by
  constructor
  · intro h
    have H : shortTest s d x e := (coeff_iff hb hl hr _).mp h
    exact poly_eq hl hr fun j _ => (finite_to_all s d he x).mp H j
  · intro h i _; rw [h]

/-- A positive prefix length for the candidate test and for proposed
families where the first trace is needed to invoke extraction. -/
def count (m : ℕ) : ℕ := if m ≤ 10 ∨ m%12 = 5 then 1 else 2

theorem candidate_euler (m : ℕ) {x z : ℝ} (h : x = z ∨ paired x z)
    {l r : List ℂ} {b : ℂ} (hb : b ≠ 0)
    (hl : represents l b (fun j => p (c x j) m))
    (hr : represents r b (fun j => Fusion.eval (Fusion.v m) (c x j) (c z j))) :
    (∀ i ≤ count m, (poly l).coeff i = (poly r).coeff i) ↔ poly l = poly r := by
  refine ⟨fun hpre => poly_eq hl hr ?_, fun h i _ => by rw [h]⟩
  apply (candidate_local h m).mpr
  intro hz
  subst z
  have H := (coeff_iff hb hl hr _).mp hpre
  simp only [on_diagonal] at H
  by_cases h4 : m ≤ 4
  · exact Or.inl h4
  have hm : 5 ≤ m := by omega
  by_cases h10 : m ≤ 10
  · have hh := H 1 le_rfl (by simp [count,h10])
    rw [c_one] at hh
    have := (one_trace m hm h10 x).mp hh
    unfold admits ordinary
    tauto
  have h1 := H 1 le_rfl (by unfold count; split <;> decide)
  rw [c_one] at h1
  by_cases h5 : m%12 = 5
  · exact Or.inr (Or.inl (single_five m h5 x h1))
  have h2 := H 2 (by decide) (by simp [count,h10,h5])
  exact (diagonal_iff _ _).mp ((two_iff_all m x).mp ⟨h1,h2⟩)

end Isolated.Euler
