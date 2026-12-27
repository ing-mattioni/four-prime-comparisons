import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite-dimensional complex coincidence majorant and two trace vectors. -/
noncomputable section
namespace TraceComparison.Projection
open Finset Complex
open scoped ComplexConjugate

variable {n : ℕ}

def energy (v : Fin n → ℂ) : ℝ := ∑ i, normSq (v i)

def term (v w : Fin n → ℂ) (i : Fin n) : ℂ :=
  v i * conj (w i) / (energy w : ℂ)

def error (v w : Fin n → ℂ) (i j : Fin n) : ℝ :=
  (term v w i * conj (term v w j)).re -
    if i = j then normSq (w i) / (energy w)^2 else 0

def kernel (v w : Fin n → ℂ) : ℝ := normSq (∑ i, term v w i)

theorem kernel_nonneg (v w : Fin n → ℂ) : 0 ≤ kernel v w := normSq_nonneg _

theorem on_diagonal (v : Fin n → ℂ) (hv : 0 < energy v) : kernel v v = 1 := by
  have hc : (energy v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.ne'
  have he : (∑ i, (normSq (v i) : ℂ)) = (energy v : ℂ) := by
    exact (map_sum ofRealHom (fun i => normSq (v i)) univ).symm
  unfold kernel term
  simp_rw [mul_conj]
  rw [← sum_div, he, div_self hc, map_one]

private lemma re_sum (f : Fin n → ℂ) : (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum reAddGroupHom f univ

theorem expansion (v w : Fin n → ℂ) (hw : 0 < energy w) :
    kernel v w = (∑ i, ∑ j, error v w i j) + 1 / energy w := by
  have hex : kernel v w = ∑ i, ∑ j, (term v w i * conj (term v w j)).re := by
    have hr : kernel v w = ((∑ i, term v w i) * conj (∑ i, term v w i)).re := by
      rw [mul_conj, ofReal_re]; rfl
    rw [hr, map_sum, sum_mul]
    simp_rw [mul_sum, re_sum]
  have hdiag : (∑ i, ∑ j : Fin n, if i = j then normSq (w i) / (energy w)^2 else 0)
      = 1 / energy w := by
    simp only [sum_ite_eq, mem_univ, if_true]
    rw [← sum_div, show (∑ i, normSq (w i)) = energy w from rfl]
    field_simp
  unfold error
  simp_rw [sum_sub_distrib]
  rw [hdiag, sub_add_cancel, hex]

/-- The ranks 1, 2, 3 and 4, with determinant normalization. -/
def four (z : ℂ) : Fin 4 → ℂ
  | 0 => 1
  | 1 => z
  | 2 => ((normSq z - 1 : ℝ) : ℂ)
  | 3 => z * ((normSq z - 2 : ℝ) : ℂ)

/-- The ranks 1, 3 and 5 for the zero-trace comparison. -/
def oddVec (z : ℂ) : Fin 3 → ℂ
  | 0 => 1
  | 1 => ((normSq z - 1 : ℝ) : ℂ)
  | 2 => ((normSq z ^ 2 - 3 * normSq z + 1 : ℝ) : ℂ)

theorem energy_zero : energy (oddVec 0) = 3 := by
  norm_num [energy, Fin.sum_univ_succ, oddVec, normSq_ofReal]

def H (x : ℝ) : ℝ := 3 + (x-1)^3

theorem energy_four (z : ℂ) : energy (four z) = H (normSq z) := by
  simp only [energy, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change normSq (1 : ℂ) + (normSq z + (normSq ((normSq z - 1 : ℝ) : ℂ) + (normSq (z * ((normSq z - 2 : ℝ) : ℂ)) + 0))) = _
  rw [map_one, normSq_mul, normSq_ofReal, normSq_ofReal, H]
  ring

theorem H_pos {x : ℝ} (hx : 0 ≤ x) : 0 < H x := by
  have hi : H x = 1 + x + (x-1)^2 + x*(x-2)^2 := by unfold H; ring
  rw [hi]
  positivity

theorem factorization (x : ℝ) :
    (30-7*x)*H x - 60 = x*(4-x)*(7*x^2 - 23*x + 19) := by unfold H; ring

/-- A sum of squares plus a term nonnegative on x ≤ 4. -/
theorem slack (x : ℝ) : 277*(40*(7*x^2 - 23*x + 19) - H x) =
    (277*x-457)^2 + 9 + 277*(4-x)*(x-1)^2 := by unfold H; ring

def envelope (x : ℝ) : ℝ := (30-7*x)/60 - x*(4-x)/2400

theorem quadratic_bound {x : ℝ} (h0 : 0 ≤ x) (h4 : x ≤ 4) :
    1 / H x ≤ envelope x := by
  have hq : 0 ≤ 40*(7*x^2 - 23*x + 19) - H x := by
    have h : 0 ≤ 277*(4-x)*(x-1)^2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h4)) (sq_nonneg _)
    linarith only [slack x, h, sq_nonneg (277*x-457)]
  have hid : 2400*(envelope x * H x - 1) =
      x*(4-x)*(40*(7*x^2 - 23*x + 19) - H x) := by
    unfold envelope H
    ring
  apply (div_le_iff₀ (H_pos h0)).mpr
  linarith only [hid, mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h4)) hq]

end TraceComparison.Projection
