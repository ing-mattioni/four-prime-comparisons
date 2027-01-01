module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
Binary Gaussian sums on the imaginary axis. The real form is strictly
positive definite exactly when A > 0 and N = 4 A C - B² > 0. Completing
the square both ways supplies a summable product majorant. We will apply
Poisson summation in one coordinate, keeping the other coordinate fixed.
-/
@[expose] public section
open Real
namespace Level23.FamPoisson
noncomputable section

def Q (A B C : ℝ) (p : ℤ × ℤ) := A * (p.1 : ℝ)^2 + B * p.1 * p.2 + C * (p.2 : ℝ)^2

def term (A B C t : ℝ) (p : ℤ × ℤ) := Real.exp (-2 * Real.pi * t * Q A B C p)

def theta (A B C t : ℝ) := ∑' p, term A B C t p

def gaussian (d : ℝ) (x : ℤ) := Real.exp (-π * (d * (x : ℝ) ^ 2))

theorem summable_gaussian {d : ℝ} (hd : 0 < d) : Summable (gaussian d) := by
  unfold gaussian
  simpa only [pow_zero,one_mul,mul_zero,zero_mul,sub_zero] using
    summable_pow_mul_jacobiTheta₂_term_bound 0 hd 0

theorem summable_prod {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    Summable fun p : ℤ × ℤ => gaussian d p.1 * gaussian e p.2 :=
  (summable_gaussian hd).mul_of_nonneg (summable_gaussian he)
    (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)

variable {A B C N t : ℝ}

theorem right_pos (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N) : 0 < C := by
  by_contra! h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, sq_nonneg B]

theorem lower_bound (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N) (p : ℤ × ℤ) :
    N / (4*C) * (p.1 : ℝ)^2 + N / (4*A) * (p.2 : ℝ)^2 ≤ 2 * Q A B C p := by
  have hc := right_pos ha hn hd
  rw [two_mul]
  apply add_le_add
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),← hd]
    unfold Q
    nlinarith only [sq_nonneg (B * p.1 + 2*C*p.2)]
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),← hd]
    unfold Q
    nlinarith only [sq_nonneg (2*A*p.1 + B*p.2)]

theorem summable (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N) (ht : 0 < t) :
    Summable (term A B C t) := by
  have hc := right_pos ha hn hd
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun p => ?_)
    (summable_prod (d := t * (N / (4*C))) (e := t * (N / (4*A))) (by positivity) (by positivity))
  unfold term gaussian
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (lower_bound ha hn hd p) (mul_pos pi_pos ht).le]

/-- First coordinate y is the old lattice index. Second coordinate is the
Fourier frequency dual to x. The real part is diagonal. -/
def dual (A B N t : ℝ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.ofReal (-π * (N*t/(2*A) * (p.1 : ℝ)^2) + -π * (1/(2*A*t) * (p.2 : ℝ)^2)) +
    Complex.ofReal (π * B / A * p.1 * p.2) * Complex.I)

theorem dual_norm (p : ℤ × ℤ) :
    ‖dual A B N t p‖ = gaussian (N*t/(2*A)) p.1 * gaussian (1/(2*A*t)) p.2 := by
  rw [dual, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_exp, Complex.ofReal_re, Real.exp_add]
  rfl

theorem summable_dual (ha : 0 < A) (B : ℝ) (hn : 0 < N) (ht : 0 < t) :
    Summable (dual A B N t) :=
  Summable.of_norm_bounded
    (summable_prod (d := N*t/(2*A)) (e := 1/(2*A*t)) (by positivity) (by positivity))
    (fun p => (dual_norm p).le)

end
end Level23.FamPoisson
