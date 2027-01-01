module
public import Level23.Span128Laurent
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Tactic.Ring

/-! A Laurent coefficient at weight j annihilates the image of the
difference operator g(t) - t^j. The proof uses polynomials after clearing
denominators and works over any infinite field. -/
@[expose] public section
namespace Level23.LineB.Density
noncomputable section
open Polynomial

variable {k : Type*} [Field k]

theorem coeff_dilate (p : Polynomial k) (t : k) (d : ℕ) :
    (p.comp (C t * X)).coeff d = t ^ d * p.coeff d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,mul_add]
  | monomial n a =>
    rw [monomial_comp,mul_pow,← mul_assoc,← map_pow,← map_mul,
      C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
    split
    · next e => rw [e,mul_comm]
    · rw [mul_zero]

theorem difference [Infinite k] (t : kˣ) {n m : ℕ} (d : ℕ)
    (a : kˣ → k) (p f : Polynomial k)
    (hp : ∀ u : kˣ, p.eval u.val = u.val ^ n *
      (a (t*u) - t.val ^ ((d : ℤ) - (n : ℤ)) * a u))
    (hf : ∀ u : kˣ, f.eval u.val = u.val ^ m * a u) :
    p.coeff d = 0 := by
  let F := X^n * f
  have hF (u : kˣ) : F.eval u.val = u.val ^ (n + m) * a u := by
    rw [show F = X^n * f from rfl,eval_mul,eval_pow,eval_X,hf,pow_add,mul_assoc]
  have ht : t.val^(n+m) * t.val ^ ((d : ℤ) - (n : ℤ)) = t.val^(d+m) := by
    rw [← zpow_natCast,← zpow_natCast t.val (d+m),← zpow_add₀ t.ne_zero]
    congr 1
    omega
  have poly : C (t.val^(n+m)) * (X^m * p) =
      F.comp (C t.val * X) - C (t.val^(d+m)) * F := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))).mono
    intro x hx
    let u : kˣ := Units.mk0 x hx.2
    change eval u.val _ = eval u.val _
    rw [eval_mul,eval_C,eval_mul,eval_pow,eval_X,hp,eval_sub,eval_comp,
      show eval u.val (C t.val * X) = (t*u).val by rw [eval_mul,eval_C,eval_X,Units.val_mul],
      hF,eval_mul,eval_C,hF,
      Units.val_mul,mul_pow,← ht,pow_add u.val]
    ring
  have h := congrArg (fun r : Polynomial k => r.coeff (d+m)) poly
  change (C _ * (X^m * p)).coeff (d+m) = (_ - _ : Polynomial k).coeff (d+m) at h
  rw [coeff_C_mul,coeff_X_pow_mul,coeff_sub,coeff_dilate,coeff_C_mul,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ t.ne_zero)

end
end Level23.LineB.Density
