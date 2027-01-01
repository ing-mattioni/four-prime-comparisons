module

public import Level23.FamPoisson
public import Level23.FamPoissonShiftBound

/-!
For real shifts (u,v), Poisson transformation interchanges translation and
the character exp(2πi(uy−vx)) for the alternating pairing. We use the
one-variable Gaussian identity at both parameters, requiring only t > 0.
-/
@[expose] public section
open Real
namespace Level23.FamPoisson
noncomputable section

theorem row_transform {d : ℝ} (hd : 0 < d) (b c : ℂ) (f g : ℤ → ℂ)
    (hf : ∀ x : ℤ, f x = Complex.exp (c + (-↑π * ↑d * (x : ℂ)^2 + 2 * ↑π * b * (x : ℂ))))
    (hg : ∀ x : ℤ, g x = Complex.exp (c + -↑π / ↑d * ((x : ℂ) + Complex.I * b) ^ 2)) :
    (∑' x, f x) = (↑(1 / Real.sqrt d) : ℂ) * ∑' x, g x := by
  have hd' : 0 < (d : ℂ).re := by rwa [Complex.ofReal_re]
  simp_rw [hf,hg,Complex.exp_add c,tsum_mul_left]
  rw [Complex.tsum_exp_neg_quadratic hd',mul_left_comm,Real.sqrt_eq_rpow,
    Complex.ofReal_div,Complex.ofReal_cpow hd.le,Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]

variable {A B C N t : ℝ}

set_option maxHeartbeats 800000 in
theorem poisson_shift_row (ha : 0 < A) (hd : 4*A*C-B^2=N) (ht : 0 < t)
    (u v : ℝ) (y : ℤ) :
    ((∑' x : ℤ, shiftTerm A B C t u v (x,y) : ℝ) : ℂ) =
    (↑(1 / Real.sqrt (2*A*t)) : ℂ) * ∑' x : ℤ, mixed A B N t u v (y,x) := by
  rw [Complex.ofReal_tsum]
  refine row_transform (by positivity)
    (Complex.ofReal (-2*A*t*u - B*t*(y+v)))
    (Complex.ofReal (-2*π*t*(A*u^2 + B*u*(y+v) + C*((y:ℝ)+v)^2))) _ _ ?_ ?_
  · intro x
    rw [shiftTerm,Qs,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  · intro x
    rw [mixed,← hd]
    congr 1
    push_cast
    have ha' : (A : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

set_option maxHeartbeats 800000 in
theorem poisson_twist_row (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N)
    (ht : 0 < t) (u v : ℝ) (x : ℤ) :
    (∑' y : ℤ, twistTerm A B C (1/(N*t)) u v (y,x)) =
    (↑(1 / Real.sqrt (2*A*(1/(N*t)))) : ℂ) * ∑' y : ℤ, mixed A B N t u v (y,x) := by
  refine row_transform (by positivity)
    (Complex.ofReal (-B*(1/(N*t))*x) - Complex.I * v)
    (Complex.ofReal (-2*π*(1/(N*t))*C*(x:ℝ)^2) + Complex.ofReal (2*π*u*x)*Complex.I)
    _ _ ?_ ?_
  · intro y
    rw [twistTerm,Q]
    congr 1
    push_cast
    ring
  · intro y
    rw [mixed]
    congr 1
    push_cast
    have ha' : (A : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hd' : 4*(A:ℂ)*C-B^2=(N:ℂ) := by exact_mod_cast hd
    rw [mul_sub Complex.I, ← mul_assoc Complex.I Complex.I, ← pow_two Complex.I, Complex.I_sq]
    field_simp
    ring_nf
    rw [Complex.I_sq,← hd']
    ring

theorem poisson_shift (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N)
    (ht : 0 < t) (u v : ℝ) :
    ((∑' p, shiftTerm A B C t u v p : ℝ) : ℂ) =
    (↑(1 / Real.sqrt (2*A*t)) : ℂ) * ∑' p, mixed A B N t u v p := by
  have hs := (summable_shift ha hn hd ht u v).prod_symm
  have hv := (Equiv.prodComm ℤ ℤ).tsum_eq (shiftTerm A B C t u v)
  rw [← hv, (summable_mixed ha B hn ht u v).tsum_prod]
  change ((∑' p : ℤ × ℤ, shiftTerm A B C t u v p.swap : ℝ) : ℂ) = _
  rw [hs.tsum_prod, Complex.ofReal_tsum,← tsum_mul_left]
  exact tsum_congr fun y => poisson_shift_row ha hd ht u v y

theorem poisson_twist (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N)
    (ht : 0 < t) (u v : ℝ) :
    (∑' p, twistTerm A B C (1/(N*t)) u v p) =
    (↑(1 / Real.sqrt (2*A*(1/(N*t)))) : ℂ) * ∑' p, mixed A B N t u v p := by
  have hs := (summable_twist ha hn hd (t := 1/(N*t)) (by positivity) u v).prod_symm
  have hm := (summable_mixed ha B hn ht u v).prod_symm
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (twistTerm A B C (1/(N*t)) u v),
    ← (Equiv.prodComm ℤ ℤ).tsum_eq (mixed A B N t u v)]
  change (∑' p : ℤ × ℤ, twistTerm A B C (1/(N*t)) u v p.swap) =
    _ * (∑' p : ℤ × ℤ, mixed A B N t u v p.swap)
  rw [hs.tsum_prod,hm.tsum_prod,← tsum_mul_left]
  exact tsum_congr fun x => poisson_twist_row ha hn hd ht u v x

/-- Shifted Fricke transformation on the imaginary axis. No rationality
condition on the shift or integrality of the coefficients is needed. -/
theorem fricke_shift (ha : 0 < A) (hn : 0 < N) (hd : 4*A*C-B^2=N)
    (ht : 0 < t) (u v : ℝ) :
    ((∑' p, shiftTerm A B C t u v p : ℝ) : ℂ) =
      Complex.ofReal (1 / (Real.sqrt N * t)) * ∑' p, twistTerm A B C (1/(N*t)) u v p := by
  rw [poisson_shift ha hn hd ht,poisson_twist ha hn hd ht,factor_exchange ha hn ht,
    ← mul_assoc,← Complex.ofReal_mul]
  have h : Real.sqrt N * t ≠ 0 := by positivity
  rw [← mul_assoc,div_mul_cancel₀ _ h,one_mul]

end
end Level23.FamPoisson
