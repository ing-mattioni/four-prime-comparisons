import Isolated.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Hermite interpolation for symmetric powers

We divide by the three monic linear factors successively, including the
repeated node. We then prove the generating function identity in the ring
of formal power series over real polynomials. Specialization to a square
and a coefficient comparison give a uniform lower bound, without assuming
the traces are tempered or imposing an upper bound on the degree.
-/

noncomputable section

namespace Isolated.Hermite
open Polynomial

/-- Only indices 0 and 1 are used for parity. -/
def Q (e : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X - C (if e = 0 then 1 else 2)
  | k+2 => (X - C 2) * Q e (k+1) - Q e k

private theorem p_four (x : ℝ) (n : ℕ) :
    p x (n+4) = (x^2-2) * p x (n+2) - p x n := by
  rw [p, p, p]
  ring

theorem trace_eq (x : ℝ) (e k : ℕ) (he : e ≤ 1) :
    p x (2*k+e) = x^e * (Q e k).eval (x^2) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> simp [p, Q]
  | one =>
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;>
      norm_num [p, Q] <;> ring
  | more k hk hk1 =>
    rw [show 2*(k+2)+e = 2*k+e+4 by omega, p_four,
      show 2*k+e+2 = 2*(k+1)+e by omega, hk1, hk, Q, eval_sub, eval_mul,
      eval_sub, eval_X, eval_C]
    ring

theorem Q_spec (e k : ℕ) : (Q e k).Monic ∧ (Q e k).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Q]
  | one => exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  | more k hk hk1 =>
    have hm := (monic_X_sub_C (2:ℝ)).mul hk1.1
    have hd : ((X - C 2) * Q e (k+1)).natDegree = k+2 := by
      rw [natDegree_mul (monic_X_sub_C (2:ℝ)).ne_zero hk1.1.ne_zero,
        natDegree_X_sub_C, hk1.2]
      omega
    have hlt : (Q e k).natDegree < ((X - C 2) * Q e (k+1)).natDegree := by
      rw [hk.2, hd]
      omega
    rw [Q]
    exact ⟨hm.sub_of_left ((natDegree_lt_natDegree_iff hk.1.ne_zero).mp hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd⟩

/-- One step in the Newton form of the interpolation. -/
def dd (a : ℝ) (f : ℕ → Polynomial ℝ) (k : ℕ) : Polynomial ℝ :=
  f k /ₘ (X - C a)

private theorem div_step (a : ℝ) (f : ℕ → Polynomial ℝ) (k : ℕ) :
    C ((f k).eval a) + (X - C a) * dd a f k = f k := by
  rw [← modByMonic_X_sub_C_eq_C_eval]
  exact modByMonic_add_div (f k) (monic_X_sub_C a)

/-- Hermite interpolant with nodes 1, 4 and 4. -/
def J (e k : ℕ) : Polynomial ℝ :=
  C ((Q e k).eval 1) + (X - C 1) *
    (C ((dd 1 (Q e) k).eval 4) + (X - C 4) * C ((dd 4 (dd 1 (Q e)) k).eval 4))

/-- The quotient by the cubic interpolation factor. -/
def H (e : ℕ) : ℕ → Polynomial ℝ := dd 4 (dd 4 (dd 1 (Q e)))

theorem decomp (e k : ℕ) : Q e k = J e k + (X - 1) * (X - 4)^2 * H e k := by
  have h := div_step 1 (Q e) k
  rw [← div_step 4 (dd 1 (Q e)) k, ← div_step 4 (dd 4 (dd 1 (Q e))) k] at h
  unfold J H
  refine h.symm.trans ?_
  simp only [map_one, map_ofNat]
  ring

theorem J_degree (e k : ℕ) : (J e k).natDegree ≤ 2 := by
  unfold J
  compute_degree!

private theorem dd_degree (a : ℝ) (f : ℕ → Polynomial ℝ) (k : ℕ) :
    (dd a f k).natDegree = (f k).natDegree - 1 := by
  rw [dd, natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]

theorem H_degree (e k : ℕ) (_hk : 3 ≤ k) : (H e k).natDegree = k - 3 := by
  rw [H, dd_degree, dd_degree, dd_degree, (Q_spec e k).2]
  omega

private theorem dd_monic (a : ℝ) (f : ℕ → Polynomial ℝ) (k : ℕ)
    (hm : (f k).Monic) (hd : 0 < (f k).natDegree) : (dd a f k).Monic := by
  have h : (f k).degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero]
    exact_mod_cast hd.ne'
  exact (leadingCoeff_divByMonic_X_sub_C _ h a).trans hm

theorem H_monic (e k : ℕ) (hk : 3 ≤ k) : (H e k).Monic := by
  unfold H
  apply dd_monic
  · apply dd_monic
    · exact dd_monic _ _ _ (Q_spec e k).1 (by rw [(Q_spec e k).2]; omega)
    · rw [dd_degree, (Q_spec e k).2]; omega
  · rw [dd_degree, dd_degree, (Q_spec e k).2]; omega

theorem H_zero (e k : ℕ) (hk : k < 3) : H e k = 0 := by
  unfold H
  apply (divByMonic_eq_zero_iff (monic_X_sub_C (4:ℝ))).mpr
  rw [degree_X_sub_C]
  apply lt_of_le_of_lt degree_le_natDegree
  rw [dd_degree, dd_degree, (Q_spec e k).2, show k-1-1 = 0 by omega]
  exact_mod_cast (show (0:ℕ) < 1 by decide)

private theorem at_two (n : ℕ) : p 2 n = ↑(n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [p]
  | one => norm_num [p]
  | more n hn hn1 =>
    rw [p, hn, hn1]
    push_cast
    ring

theorem J_rank (e k : ℕ) (he : e ≤ 1) : (2:ℝ)^e * (J e k).eval 4 = ↑(2*k+e+1) := by
  rw [← at_two, trace_eq _ _ _ he, decomp]
  norm_num

/-! ## The generating functions -/

local notation "u" => PowerSeries.X
local notation "cₛ" => PowerSeries.C
local notation "P" => Polynomial ℝ
local notation "S" => PowerSeries (Polynomial ℝ)

/-- The normalized trace recurrence denominator. -/
private def D {R : Type} [CommRing R] (z : R) : PowerSeries R :=
  1 - cₛ (z - 2) * u + u^2

private def delta (e : ℕ) : ℝ := if e = 0 then 1 else 0

private theorem gen_Q (e : ℕ) :
    D (X : P) * PowerSeries.mk (Q e) * 1 = 1 + cₛ (C (delta e)) * u := by
  have hc : C (2:ℝ) = (2:P) := by rw [map_ofNat]
  rw [mul_one, D, add_mul, sub_mul, one_mul, mul_assoc, pow_two, mul_assoc u]
  apply PowerSeries.ext
  rintro (_|_|k)
  · simp [Q]
  · simp only [map_add, map_sub (PowerSeries.coeff _), PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one,
      PowerSeries.coeff_X]
    by_cases h : e = 0 <;> norm_num [Q, delta, h, hc]
  · simp only [map_add, map_sub (PowerSeries.coeff _), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_one, PowerSeries.coeff_X]
    simp [Q, hc]

/-- Substituting a constant into each coefficient. -/
private def atNode (a : ℝ) : S →+* S := PowerSeries.map (compRingHom (C a))

private theorem div_series (a : ℝ) (f : ℕ → P) :
    cₛ (X - C a) * PowerSeries.mk (dd a f) =
    PowerSeries.mk f - atNode a (PowerSeries.mk f) := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, map_sub, atNode,
    PowerSeries.coeff_map, PowerSeries.coeff_mk, coe_compRingHom_apply, comp_C]
  exact eq_sub_of_add_eq' (div_step a f k)

private theorem div_gen (a : ℝ) {f : ℕ → P} {A B : S}
    (h : D (X : P) * PowerSeries.mk f * B = A)
    (hA : atNode a A = A) (hB : atNode a B = B) :
    D (X : P) * PowerSeries.mk (dd a f) * (D (C a) * B) = u * A := by
  have hc : D (C a) * atNode a (PowerSeries.mk f) * B = A := by
    have hh := congrArg (atNode a) h
    rw [map_mul, map_mul, hB, hA] at hh
    have hs : atNode a (D (X : P)) = D (C a) := by
      simp [atNode, D, coe_compRingHom_apply]
    rwa [hs] at hh
  have hn : cₛ (X - C a) ≠ (0 : S) := by
    intro hz
    have hz' := congrArg PowerSeries.constantCoeff hz
    rw [PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_zero] at hz'
    exact (monic_X_sub_C a).ne_zero hz'
  have hd : D (C a) - D (X : P) = cₛ (X - C a) * u := by
    simp only [D, map_sub]
    ring
  apply mul_left_cancel₀ hn
  calc
    _ = D (X : P) * (cₛ (X - C a) * PowerSeries.mk (dd a f)) * (D (C a) * B) := by ring
    _ = D (C a) * (D (X : P) * PowerSeries.mk f * B) -
        D (X : P) * (D (C a) * atNode a (PowerSeries.mk f) * B) := by rw [div_series]; ring
    _ = _ := by rw [h, hc, ← sub_mul, hd, mul_assoc]

private theorem gen_H (e : ℕ) :
    D (X : P) * PowerSeries.mk (H e) * (D 4 ^ 2 * D 1) =
      u^3 * (1 + cₛ (C (delta e)) * u) := by
  have h₁ := div_gen 1 (gen_Q e)
    (by simp [atNode, coe_compRingHom_apply]) (by simp)
  have h₂ := div_gen 4 h₁
    (by simp [atNode, coe_compRingHom_apply]) (by simp [atNode, D, coe_compRingHom_apply])
  have h₃ := div_gen 4 h₂
    (by simp [atNode, coe_compRingHom_apply]) (by simp [atNode, D, coe_compRingHom_apply])
  simp only [map_one, map_ofNat, mul_one] at h₃
  unfold H
  convert h₃ using 1 <;> ring

private theorem gen_special (e : ℕ) (t : ℝ) :
    D t * PowerSeries.map (evalRingHom t) (PowerSeries.mk (H e)) * (D 4 ^ 2 * D 1) =
      u^3 * (1 + cₛ (delta e) * u) := by
  have h := congrArg (PowerSeries.map (evalRingHom t)) (gen_H e)
  simpa [D] using h

/-- The order-three recurrence for the squares follows by eliminating
the cross terms in four consecutive traces. -/
private theorem sq_rec (x : ℝ) (k : ℕ) :
    (p x (k+3))^2 - (p x (k+2))^2 =
    (x^2-2) * ((p x (k+2))^2 - (p x (k+1))^2) - ((p x (k+1))^2 - (p x k)^2) := by
  rw [p, p]
  ring

private def squares (x : ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => (p x k)^2

private theorem gen_squares (x : ℝ) :
    D (x^2) * ((1-u) * squares x) = 1 + u := by
  rw [D, add_mul, sub_mul, one_mul, mul_assoc, pow_two u, mul_assoc u, sub_mul, one_mul]
  apply PowerSeries.ext
  rintro (_|_|_|k)
  · simp [squares, p]
  · simp only [map_add, map_sub (PowerSeries.coeff _), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, PowerSeries.coeff_X, squares]
    norm_num [p]
  · simp only [map_add, map_sub (PowerSeries.coeff _), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, PowerSeries.coeff_X, squares]
    norm_num [p]
    ring
  · simp only [map_add, map_sub (PowerSeries.coeff _), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_one,
      PowerSeries.coeff_X, squares]
    simp
    linear_combination sq_rec x k

private theorem den_id : D (4:ℝ) ^ 2 * D 1 * (1+u) = (1-u)^2 * (1-u^2) * (1-u^3) := by
  simp only [D, map_sub, map_one, map_ofNat]
  ring

private theorem gen_positive (e : ℕ) (x : ℝ) :
    (1-u^3) * ((1-u^2) * ((1-u) *
      PowerSeries.map (evalRingHom (x^2)) (PowerSeries.mk (H e)))) =
      u^3 * ((1 + cₛ (delta e) * u) * squares x) := by
  have hn : D (x^2) * (1-u) ≠ 0 := by
    intro hz
    have := congrArg PowerSeries.constantCoeff hz
    simp [D] at this
  apply mul_left_cancel₀ hn
  generalize he : PowerSeries.map (evalRingHom (x^2)) (PowerSeries.mk (H e)) = G
  have hs := gen_special e (x^2)
  rw [he] at hs
  calc
    _ = D (x^2) * G * ((1-u)^2 * (1-u^2) * (1-u^3)) := by ring
    _ = D (x^2) * G * (D 4 ^ 2 * D 1) * (1+u) := by rw [← den_id]; ring
    _ = _ := by rw [hs, ← gen_squares]; ring

/-! ## Positivity by coefficient comparison -/

private def PositiveThird (s : PowerSeries ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ PowerSeries.coeff n s) ∧ 1 ≤ PowerSeries.coeff 3 s

/-- Removing a factor 1-u^d can only increase the coefficients. -/
private theorem remove_factor (d : ℕ) (hd : 0 < d) {s : PowerSeries ℝ}
    (h : PositiveThird ((1-u^d) * s)) : PositiveThird s := by
  have ha (n : ℕ) : (if d ≤ n then PowerSeries.coeff (n-d) s else (0:ℝ)) ≤
      PowerSeries.coeff n s := by
    have hh := h.1 n
    rwa [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', sub_nonneg] at hh
  have hpos (n : ℕ) : 0 ≤ PowerSeries.coeff n s := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      apply le_trans _ (ha n)
      split_ifs with hle
      · exact ih _ (by omega)
      · exact le_rfl
  refine ⟨hpos, h.2.trans ?_⟩
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  apply sub_le_self
  split_ifs
  · apply hpos
  · exact le_rfl

private theorem numerator (e : ℕ) (x : ℝ) :
    PositiveThird (u^3 * ((1 + cₛ (delta e) * u) * squares x)) := by
  constructor
  · intro n
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul]
      have hd : 0 ≤ delta e := by unfold delta; split <;> norm_num
      apply add_nonneg
      · exact sq_nonneg _
      · apply mul_nonneg hd
        cases n-3
        · rw [PowerSeries.coeff_zero_X_mul]
        · rw [PowerSeries.coeff_succ_X_mul]
          exact sq_nonneg _
    · exact le_rfl
  · simp [PowerSeries.coeff_X_pow_mul', squares, p]

/-- Every remainder after the first three is bounded below by one on the
entire nonnegative real axis. -/
theorem H_lower (e k : ℕ) (hk : 3 ≤ k) (t : ℝ) (ht : 0 ≤ t) :
    1 ≤ (H e k).eval t := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, t = x^2 := ⟨Real.sqrt t, (Real.sq_sqrt ht).symm⟩
  let G := PowerSeries.map (evalRingHom (x^2)) (PowerSeries.mk (H e))
  have hs : PositiveThird ((1-u^3) * ((1-u^2) * ((1-u) * G))) := by
    rw [show (1-u^3) * ((1-u^2) * ((1-u) * G)) = _ from gen_positive e x]
    exact numerator e x
  have h := remove_factor 2 (by decide) (remove_factor 3 (by decide) hs)
  have starting := (remove_factor 1 (by decide) (s := G) (by rwa [pow_one])).2
  have mono : Monotone (fun k : ℕ => PowerSeries.coeff k G) := by
    apply monotone_nat_of_le_succ
    intro n
    have hm := h.1 (n+1)
    rwa [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, sub_nonneg] at hm
  have hh := starting.trans (mono hk)
  simpa [G] using hh

end Isolated.Hermite
