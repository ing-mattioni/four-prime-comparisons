module

public import Level23.FamPoissonBound

/-!
Absolute convergence for a real translate of the lattice, a unitary
additive twist and the common mixed lattice arising after Poisson summation.
-/
@[expose] public section
open Real
namespace Level23.FamPoisson
noncomputable section

def Qs (A B C u v : ℝ) (p : ℤ × ℤ) :=
  A * ((p.1 : ℝ) + u)^2 + B * (p.1 + u) * (p.2 + v) + C * ((p.2 : ℝ) + v)^2

def shiftTerm (A B C t u v : ℝ) (p : ℤ × ℤ) :=
  Real.exp (-2 * Real.pi * t * Qs A B C u v p)

def twistTerm (A B C t u v : ℝ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.ofReal (-2 * Real.pi * t * Q A B C p) +
    Complex.ofReal (2*Real.pi*(u*p.2 - v*p.1)) * Complex.I)

def shiftGaussian (d u : ℝ) (x : ℤ) := Real.exp (-π * (d * ((x : ℝ) + u)^2))

theorem summable_shiftGaussian {d : ℝ} (hd : 0 < d) (u : ℝ) :
    Summable (shiftGaussian d u) := by
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun x => ?_)
    ((summable_gaussian (d := d/2) (by positivity)).mul_left (Real.exp (π*d*u^2)))
  unfold shiftGaussian gaussian
  rw [← exp_add,exp_le_exp]
  linarith only [mul_nonneg (mul_pos pi_pos hd).le (sq_nonneg ((x : ℝ) + 2*u))]

variable {A B C N t : ℝ}

theorem shift_lower_bound (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N)
    (u v : ℝ) (p : ℤ × ℤ) :
    N / (4*C) * ((p.1 : ℝ) + u)^2 + N / (4*A) * ((p.2 : ℝ) + v)^2 ≤
      2 * Qs A B C u v p := by
  have hc := right_pos ha hn hd
  rw [two_mul]
  apply add_le_add
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),← hd]
    unfold Qs
    nlinarith only [sq_nonneg (B * (p.1 + u) + 2*C*(p.2 + v))]
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),← hd]
    unfold Qs
    nlinarith only [sq_nonneg (2*A*(p.1 + u) + B*(p.2 + v))]

theorem summable_shift (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N) (ht : 0 < t)
    (u v : ℝ) : Summable (shiftTerm A B C t u v) := by
  have hc := right_pos ha hn hd
  have h := (summable_shiftGaussian (d := t * (N / (4*C))) (by positivity) u).mul_of_nonneg
    (summable_shiftGaussian (d := t * (N / (4*A))) (by positivity) v)
    (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun p => ?_) h
  unfold shiftTerm shiftGaussian
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (shift_lower_bound ha hn hd u v p) (mul_pos pi_pos ht).le]

theorem norm_twist (u v : ℝ) (p : ℤ × ℤ) :
    ‖twistTerm A B C t u v p‖ = term A B C t p := by
  rw [twistTerm, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_exp, Complex.ofReal_re]
  rfl

theorem summable_twist (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N) (ht : 0 < t)
    (u v : ℝ) : Summable (twistTerm A B C t u v) :=
  Summable.of_norm_bounded (summable ha hn hd ht) (fun p => (norm_twist _ _ p).le)

/-- The first coordinate is the old index y, and the second the dual frequency ξ.
The phase is +2πiξ(u + B(y+v)/(2A)). -/
def mixed (A B N t u v : ℝ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp
    (Complex.ofReal (-π * (N*t/(2*A) * ((p.1 : ℝ) + v)^2) + -π * (1/(2*A*t) * (p.2 : ℝ)^2)) +
    Complex.ofReal (π * B / A * (p.1 + v) * p.2 + 2 * π * u * p.2) * Complex.I)

theorem norm_mixed (p : ℤ × ℤ) (u v : ℝ) :
    ‖mixed A B N t u v p‖ =
      shiftGaussian (N*t/(2*A)) v p.1 * gaussian (1/(2*A*t)) p.2 := by
  rw [mixed, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_exp, Complex.ofReal_re, Real.exp_add]
  rfl

theorem summable_mixed (ha : 0 < A) (B : ℝ) (hn : 0 < N) (ht : 0 < t) (u v : ℝ) :
    Summable (mixed A B N t u v) :=
  Summable.of_norm_bounded
    ((summable_shiftGaussian (d := N*t/(2*A)) (by positivity) v).mul_of_nonneg
      (summable_gaussian (d := 1/(2*A*t)) (by positivity))
      (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le))
    (fun p => (norm_mixed p _ _).le)

end
end Level23.FamPoisson
