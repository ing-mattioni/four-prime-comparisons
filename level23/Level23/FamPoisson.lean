module

public import Level23.FamPoissonBound

/-!
Fricke transformation of the binary theta series on the imaginary axis.
Poisson transformation in x gives a mixed lattice (y, ξ). Repeating this
at the reciprocal parameter exchanges y and ξ while preserving the phase.
Both lattice sums are absolutely convergent by FamPoissonBound.
-/
@[expose] public section
open Real
namespace Level23.FamPoisson
noncomputable section

variable {A B C N t : ℝ}

def constantPart (C t : ℝ) (y : ℤ) := Complex.exp (Complex.ofReal (-2 * π * t * C * (y : ℝ)^2))

theorem original_row (x y : ℤ) :
    (term A B C t (x,y) : ℂ) = constantPart C t y *
      Complex.exp (-↑π * ↑(2*A*t) * (x : ℂ)^2 + 2 * ↑π * ↑(-B*t*y) * (x : ℂ)) := by
  rw [term,Q,constantPart,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem dual_row (ha : 0 < A) (hd : 4*A*C-B^2=N) (ht : 0 < t) (x y : ℤ) :
    dual A B N t (y,x) = constantPart C t y *
      Complex.exp (-↑π / ↑(2*A*t) * ((x : ℂ) + Complex.I * ↑(-B*t*y)) ^ 2) := by
  rw [dual,constantPart,← Complex.exp_add,← hd]
  congr 1
  push_cast
  have ha' : (A : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem poisson_row (ha : 0 < A) (hd : 4*A*C-B^2=N) (ht : 0 < t) (y : ℤ) :
    ((∑' x : ℤ, term A B C t (x,y) : ℝ) : ℂ) =
    (↑(1 / Real.sqrt (2*A*t)) : ℂ) * ∑' x : ℤ, dual A B N t (y,x) := by
  have hd' : 0 < 2*A*t := by positivity
  have hd'' : 0 < (↑(2*A*t) : ℂ).re := by rwa [Complex.ofReal_re]
  rw [Complex.ofReal_tsum]
  simp_rw [original_row, dual_row ha hd ht, tsum_mul_left]
  rw [Complex.tsum_exp_neg_quadratic hd'',mul_left_comm,Real.sqrt_eq_rpow,
    Complex.ofReal_div,Complex.ofReal_cpow hd'.le,Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]

theorem poisson (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N) (ht : 0 < t) :
    (theta A B C t : ℂ) =
    (↑(1 / Real.sqrt (2*A*t)) : ℂ) * ∑' p, dual A B N t p := by
  have hs := (summable ha hn hd ht).prod_symm
  have hv := (Equiv.prodComm ℤ ℤ).tsum_eq (term A B C t)
  unfold theta
  rw [← hv, (summable_dual ha B hn ht).tsum_prod]
  change ((∑' p : ℤ × ℤ, term A B C t p.swap : ℝ) : ℂ) = _
  rw [hs.tsum_prod, Complex.ofReal_tsum,← tsum_mul_left]
  exact tsum_congr fun y => poisson_row ha hd ht y

theorem dual_exchange (ha : 0 < A) (B : ℝ) (hn : 0 < N) (ht : 0 < t) (p : ℤ × ℤ) :
    dual A B N (1/(N*t)) p = dual A B N t p.swap := by
  unfold dual
  congr 2
  · congr 1
    dsimp
    field_simp
    ring
  · congr 2
    dsimp
    ring

theorem factor_exchange (ha : 0 < A) (hn : 0 < N) (ht : 0 < t) :
    1 / Real.sqrt (2*A*(1/(N*t))) = Real.sqrt N * t * (1 / Real.sqrt (2*A*t)) := by
  have h : Real.sqrt (2*A*t) = Real.sqrt N * t * Real.sqrt (2*A*(1/(N*t))) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [sq_sqrt (by positivity), mul_pow, mul_pow, sq_sqrt hn.le, sq_sqrt (by positivity)]
    field_simp
  rw [h]
  field_simp

/-- Weight-one Fricke transformation with determinant N = 4AC − B². -/
theorem fricke (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N) (ht : 0 < t) :
    theta A B C (1/(N*t)) = Real.sqrt N * t * theta A B C t := by
  have hs : (∑' p, dual A B N (1/(N*t)) p) = ∑' p, dual A B N t p :=
    (tsum_congr (dual_exchange ha B hn ht)).trans ((Equiv.prodComm ℤ ℤ).tsum_eq _)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,poisson ha hn hd ht,poisson ha hn hd (by positivity),hs,
    factor_exchange ha hn ht,Complex.ofReal_mul,mul_assoc]

end
end Level23.FamPoisson
