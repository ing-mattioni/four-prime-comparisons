import Isolated.FiniteEval
import Isolated.Hermite
import Isolated.Double

/-! # Soundness of the finite certificate check -/

namespace Isolated.FiniteCert
open Hermite Polynomial
noncomputable section

variable {B : ℕ} {x t : ℝ} {u v : W}

theorem seq_valid (e : ℕ) (he : e ≤ 1) (k : ℕ) (d : Valid B x u v t) :
    Valid B x (seqW e u k).1 (seqW e v k).1 ((Q e k).eval t) ∧
    Valid B x (seqW e u k).2 (seqW e v k).2 ((Q e (k+1)).eval t) := by
  induction k with
  | zero =>
    constructor
    · simpa [Q,seqW] using (Valid.const (B := B) (x := x) 1)
    · rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
      · simpa [Q,seqW] using d.sub (Valid.const 1)
      · simpa [Q,seqW] using d.sub (Valid.const 2)
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    have H := ((d.sub (Valid.const 2)).mul ih.2).sub ih.1
    rw [Q,eval_sub,eval_mul,eval_sub,eval_X,eval_C]
    push_cast at H
    exact H

theorem q_valid (m : ℕ) (d : Valid B x u v t) :
    Valid B x (qW m u) (qW m v) ((Q (m%2) (m/2)).eval t) :=
  (seq_valid (m%2) (by omega) _ d).1

theorem trace_q (m : ℕ) (y : ℝ) :
    p y m = y^(m%2)*(Q (m%2) (m/2)).eval (y^2) := by
  simpa only [Nat.div_add_mod] using trace_eq y (m%2) (m/2) (by omega)

theorem i_valid (m : ℕ) (d : Valid B x u v t) :
    Valid B x (iW m u) (iW m v) (12*interp m t) := by
  have one : Valid B x (1,0) (1,0) 1 := by simpa using (Valid.const (B:=B) (x:=x) 1)
  have zero : Valid B x (0,0) (0,0) 0 := by simpa using (Valid.const (B:=B) (x:=x) 0)
  have i1 : Valid B x (qW m (1,0)) (qW m (1,0)) (p 1 m) := by
    rw [trace_q]; simpa using q_valid m one
  have a := d.sub one
  have b := (Valid.const 4).sub d
  have c := b.mul ((Valid.const 4).mul i1)
  unfold iW interp
  by_cases e : m%2=0
  · have i0 : Valid B x (qW m (0,0)) (qW m (0,0)) (p 0 m) := by
      rw [trace_q,e,zero_pow (by decide : 2 ≠ 0),pow_zero,one_mul]
      simpa only [e] using q_valid m zero
    have H := ((d.mul c).add ((d.mul a).mul (Valid.const (m+1)))).sub
        ((a.mul b).mul ((Valid.const 3).mul i0))
    simp only [if_pos e]
    convert H using 1
    push_cast
    ring
  · have H := c.add (a.mul (Valid.const (2*(m+1))))
    simp only [if_neg e]
    convert H using 1
    push_cast
    ring

theorem f_valid (m : ℕ) (y : ℝ) (hy : y ≠ 0)
    (d : Valid B x u v (y^2))
    (h : p y m = y^(m%2)*interp m (y^2)) : Valid B x (fW m u) (fW m v) 0 := by
  rw [trace_q] at h
  have H := ((Valid.const 12).mul (q_valid m d)).sub (i_valid m d)
  rw [mul_left_cancel₀ (pow_ne_zero _ hy) h] at H
  norm_num at H
  exact H

theorem g_valid (m : ℕ) (d : Valid B x u v t) (h : auxTwo m t = 0) :
    Valid B x (gW m u) (gW m v) 0 := by
  have g : Valid B x (u.sub (2,0)).sq (v.sub (2,0)).sq ((t-2)^2) := by
    simpa using (d.sub (Valid.const 2)).sq
  have eps {p q : W} {s : ℝ} (a : Valid B x p q s) :
      Valid B x (if m%2=0 then (1,0) else p) (if m%2=0 then (1,0) else q)
        (s^(m%2)) := by
    rcases (show m%2=0 ∨ m%2=1 by omega) with he|he
    · simpa [he] using (Valid.const (B:=B) (x:=x) 1)
    · simpa [he] using a
  have a := (eps d).mul (i_valid m d).sq
  have b := (eps g).mul (i_valid m g).sq
  have H := ((((Valid.const 4).sub d).mul a.sq).sub ((Valid.const 576).mul a)).add
    ((Valid.const 144).mul (d.mul b))
  unfold gW
  convert H using 1
  unfold auxTwo at h
  push_cast
  rw [Nat.mul_comm 2 (m%2),pow_mul] at h
  linear_combination -20736 * h

theorem horner_valid (B : ℕ) (x : ℝ) (l : List W) :
    ∃ r : ℝ, Valid B x (horner B l) (horner 1 l) r := by
  induction l with
  | nil => exact ⟨_, Valid.const 0⟩
  | cons a l ih =>
    obtain ⟨_,r,s,p,q,_⟩ := ih
    simp only [horner, mul_one]
    exact ⟨_,_,_,Dig.ins a.1 p, Dig.ins a.2 q, rfl⟩

theorem sound (m : ℕ) (w : Cert) (ok : test m w = true) (x : ℝ)
    (h : p x m = x^(m%2)*interp m (x^2))
    (h' : p (x^2-2) m = (x^2-2)^(m%2)*interp m ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 := by
  by_cases hx : x=0
  · exact Or.inl (by simp [hx])
  let B := 2^w.d
  let t := x^2
  obtain ⟨_,a⟩ := horner_valid B t w.a
  obtain ⟨_,b⟩ := horner_valid B t w.b
  have d : Valid B t (B,0) (1,0) t := Valid.var
  have z := (d.mul (d.sub (Valid.const 4))).mul (d.sub (Valid.const 1))
  have D := ((a.mul (f_valid m x hx d h)).add (b.mul (g_valid m d (auxTwo_zero m x h h')))).sub
    ((Valid.const w.n).mul z.sq)
  simp only [test,Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  have h0 := D.zero ⟨ok.1.1.2,ok.1.2,ok.2⟩
  have hn : (w.n:ℝ) ≠ 0 := by exact_mod_cast ok.1.1.1.ne'
  norm_num [hn, mul_eq_zero, sub_eq_zero, sq_eq_zero_iff, t] at h0 ⊢
  tauto

end
end Isolated.FiniteCert
