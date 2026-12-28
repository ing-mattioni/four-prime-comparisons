import Isolated.Euler

/-! # Concrete determinant-one parameters

Every real normalized trace comes from a pair of complex eigenvalues.
The explicit symmetric-power list has the predicted traces at all powers.
-/

noncomputable section
namespace Isolated.Parameter

/-- A pair of complex eigenvalues of determinant one and real trace x. -/
structure Pair (x : ℝ) where
  a : ℂ
  b : ℂ
  mul : a*b = 1
  add : a+b = (x : ℂ)

theorem exists_pair (x : ℝ) : Nonempty (Pair x) := by
  obtain ⟨d,hd⟩ : ∃ d : ℂ, d^2 = (x:ℂ)^2 - 4 := by
    rcases le_total 4 (x^2) with h|h
    · refine ⟨(Real.sqrt (x^2-4) : ℂ), ?_⟩
      rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr h)]
      push_cast
      rfl
    · refine ⟨Complex.I * (Real.sqrt (4-x^2) : ℂ), ?_⟩
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr h),
        pow_two Complex.I, Complex.I_mul_I]
      push_cast
      ring
  exact ⟨⟨(x+d)/2,(x-d)/2,by linear_combination -hd/4,by ring⟩⟩

variable {x : ℝ}

theorem pair_power (u : Pair x) (n : ℕ) :
    u.a^n + u.b^n = (c x (n:ℤ) : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simpa using u.add
  | more n h h' =>
    rw [show ((n+2:ℕ):ℤ) = ((n+1:ℕ):ℤ)+1 by omega, c_step,
      show ((n+1:ℕ):ℤ)-1 = (n:ℤ) by omega, Complex.ofReal_sub, Complex.ofReal_mul,
      ← h', ← h, ← u.add]
    linear_combination -(u.a^n+u.b^n)*u.mul

/-- The eigenvalues of the symmetric power, grouped in reciprocal pairs. -/
def sym (u : Pair x) : ℕ → List ℂ
  | 0 => [1]
  | 1 => [u.a,u.b]
  | m+2 => u.a^(m+2) :: u.b^(m+2) :: sym u m

theorem sym_length (u : Pair x) (m : ℕ) : (sym u m).length = m+1 := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m h _ => simp [sym,h]

theorem sym_tr (u : Pair x) (m n : ℕ) :
    Euler.tr (sym u m) n = (p (c x (n:ℤ)) m : ℂ) := by
  let w : Pair (c x (n:ℤ)) := ⟨u.a^n,u.b^n,by rw [← mul_pow,u.mul,one_pow],pair_power u n⟩
  induction m using Nat.twoStepInduction with
  | zero => simp [sym, Euler.tr, p]
  | one => simp [sym, Euler.tr, p, pair_power]
  | more m h _ =>
    rw [sym,Euler.tr,Euler.tr,h,p_step,Complex.ofReal_add]
    have hw := pair_power w (m+2)
    simp only [w, Nat.cast_add, Nat.cast_ofNat] at hw
    rw [← hw,pow_right_comm u.a (m+2) n,pow_right_comm u.b (m+2) n]
    ring

end Isolated.Parameter
