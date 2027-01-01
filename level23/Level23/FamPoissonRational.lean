module

public import Level23.FamPoissonResidue

/-!
Weight-one Poisson formula on every vertical line with rational real
part. Group into c² translates, transform each translate, and collect
the resulting finite Fourier transform. No coprimality hypotheses.
-/
@[expose] public section
open Real
namespace Level23.FamPoisson
noncomputable section

variable {A B C : ℤ} {N t : ℝ}

theorem twist_character {c : ℕ} [NeZero c] (x y : ZMod c) (q : ℤ × ℤ) :
    twistTerm A B C t (fraction x) (fraction y) q =
      Complex.ofReal (term A B C t q) *
        ZMod.stdAddChar (x*(q.2:ZMod c)-y*(q.1:ZMod c)) := by
  let m := (x.val:ℤ)*q.2 - (y.val:ℤ)*q.1
  have he : (m : ZMod c) = x*(q.2:ZMod c)-y*(q.1:ZMod c) := by simp [m]
  rw [twistTerm,term,Complex.exp_add,Complex.ofReal_exp,← he,ZMod.stdAddChar_coe]
  congr 2
  unfold fraction m
  push_cast
  ring

def shiftedRow (A B C a : ℤ) {c : ℕ} [NeZero c] (t : ℝ)
    (r : ZMod c × ZMod c) (q : ℤ × ℤ) : ℂ :=
  twistTerm A B C t (fraction r.1) (fraction r.2) q * residueChar A B C a r

theorem row_sum (a : ℤ) (c : ℕ) [NeZero c] (q : ℤ × ℤ) :
    (∑ r : ZMod c × ZMod c, shiftedRow A B C a t r q) =
      Complex.ofReal (term A B C t q) * gauss A B C a c q := by
  rw [Fintype.sum_prod_type,gauss,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [shiftedRow,residueChar,twist_character,mul_assoc,mul_comm (ZMod.stdAddChar _),
    ← AddChar.map_add_eq_mul,← add_sub_assoc]

theorem summable_row (ha : 0 < A) (hn : 0 < N) (hd : 4*(A:ℝ)*C-(B:ℝ)^2=N)
    (ht : 0 < t) (a : ℤ) {c : ℕ} [NeZero c] (r : ZMod c × ZMod c) :
    Summable (shiftedRow A B C a t r) :=
  (summable_twist (by exact_mod_cast ha) hn hd ht (fraction r.1) (fraction r.2)).mul_right
    (residueChar A B C a r)

theorem summable_gauss_at (ha : 0 < A) (hn : 0 < N) (hd : 4*(A:ℝ)*C-(B:ℝ)^2=N)
    (ht : 0 < t) (a : ℤ) (c : ℕ) [NeZero c] :
    Summable fun q => Complex.ofReal (term A B C t q) * gauss A B C a c q := by
  simp_rw [← row_sum]
  exact summable_sum fun r _ => summable_row ha hn hd ht a r

theorem summable_gauss (ha : 0 < A) (hn : 0 < N) (hd : 4*(A:ℝ)*C-(B:ℝ)^2=N)
    (ht : 0 < t) (a : ℤ) (c : ℕ) [NeZero c] :
    Summable fun q => Complex.ofReal (term A B C (1/(N*c^2*t)) q) * gauss A B C a c q :=
  by
    have hc : 0 < (c:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
    exact summable_gauss_at ha hn hd (by positivity) a c

/-- Rational translates, including all denominators divisible by the level. -/
theorem rational (ha : 0 < A) (hn : 0 < N) (hd : 4*(A:ℝ)*C-(B:ℝ)^2=N)
    (ht : 0 < t) (a : ℤ) (c : ℕ) [NeZero c] :
    (∑' p, ratTerm A B C a c t p) = Complex.ofReal (1 / ((c:ℝ)^2 * Real.sqrt N * t)) *
      ∑' q, Complex.ofReal (term A B C (1/(N*c^2*t)) q) * gauss A B C a c q := by
  have hc : 0 < (c:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  rw [sum_residues ha hn hd ht]
  simp_rw [← row_sum]
  rw [Summable.tsum_finsetSum (fun r _ => summable_row ha hn hd
    (t := 1/(N*c^2*t)) (by positivity) a r), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hx : 0 < (c:ℝ)^2*t := by positivity
  rw [fricke_shift (by exact_mod_cast ha) hn hd hx, mul_assoc,
    show Real.sqrt N * ((c:ℝ)^2 * t) = (c:ℝ)^2 * Real.sqrt N * t by ring,
    show N * ((c:ℝ)^2 * t) = N * c^2 * t by ring, ← tsum_mul_right]
  rfl

end
end Level23.FamPoisson
