import Isolated.Basic

/-!
# An exact integer test for an identity of polynomials

For a fixed radix B and real argument x, Dig B x a h r witnesses that
a polynomial with natural coefficients takes values a, h and r at B,
1 and x. A bound h < B ensures that each coefficient is below the radix,
so the value at B determines the value at x. The two parts of a signed
expression are evaluated separately, avoiding any machine arithmetic.
-/
namespace Isolated.FiniteCert

inductive Dig (B : ℕ) (x : ℝ) : ℕ → ℕ → ℝ → Prop where
  | nil : Dig B x 0 0 0
  | ins {a h r} (k : ℕ) : Dig B x a h r →
      Dig B x (a*B + k) (h+k) (r*x + k)

variable {B : ℕ} {x : ℝ} {a b h k : ℕ} {r s : ℝ}

theorem Dig.const (n : ℕ) : Dig B x n n n := by
  simpa using Dig.ins n (Dig.nil (B := B) (x := x))

theorem Dig.var : Dig B x B 1 x := by
  simpa using Dig.ins 0 (Dig.const (B := B) (x := x) 1)

theorem Dig.add (d : Dig B x a h r) (e : Dig B x b k s) :
    Dig B x (a+b) (h+k) (r+s) := by
  induction d generalizing b k s with
  | nil => simpa
  | @ins a h r i d ih =>
    cases e with
    | nil => simpa using Dig.ins i d
    | @ins b k s j e =>
      have z := Dig.ins (i+j) (ih e)
      rw [add_mul, add_add_add_comm, add_add_add_comm h k i j,
          add_mul, Nat.cast_add, add_add_add_comm (r*x) (s*x)] at z
      exact z

theorem Dig.smul (q : ℕ) (d : Dig B x a h r) :
    Dig B x (a*q) (h*q) (r*q) := by
  induction d with
  | nil => simpa using (Dig.nil (B := B) (x := x))
  | @ins a h r i d ih =>
    have z := Dig.ins (i*q) ih
    rw [add_mul, add_mul, add_mul, mul_right_comm a, mul_right_comm r, ← Nat.cast_mul]
    exact z

theorem Dig.mul (d : Dig B x a h r) (e : Dig B x b k s) :
    Dig B x (a*b) (h*k) (r*s) := by
  induction e with
  | nil => simpa using (Dig.nil (B := B) (x := x))
  | @ins b k s i e ih =>
    have z := (Dig.ins 0 ih).add (d.smul i)
    simp only [add_zero, Nat.cast_zero, mul_add, mul_assoc] at z ⊢
    exact z

theorem Dig.zero (d : Dig B x a h r) (z : a=0) (p : 0 < B) : r = 0 := by
  induction d with
  | nil => rfl
  | @ins a h r i _ ih =>
    have hi : i = 0 := by omega
    have ha : a*B = 0 := by omega
    simp [ih ((mul_eq_zero.mp ha).resolve_right (by omega)), hi]

theorem Dig.unique (d : Dig B x a h r) (e : Dig B x b k s)
    (u : h < B) (v : k < B) (w : a=b) : r = s := by
  induction d generalizing b k s with
  | nil => exact (Dig.zero e w.symm v.bot_lt).symm
  | @ins a h r i d ih =>
    cases e with
    | nil => exact Dig.zero (Dig.ins i d) w u.bot_lt
    | @ins b k s j e =>
      have hij := congrArg (· % B) w
      dsimp only at hij
      rw [Nat.mul_comm a B, Nat.mul_comm b B, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : i < B),
          Nat.mod_eq_of_lt (by omega : j < B)] at hij
      have hb : a=b := Nat.eq_of_mul_eq_mul_right (by omega : 0 < B) (by omega)
      rw [ih e (by omega) (by omega) hb, hij]

/-- A signed number represented by its two natural parts. -/
abbrev W := ℕ × ℕ

namespace W

def add (a b : W) : W := (a.1+b.1, a.2+b.2)
def sub (a b : W) : W := (a.1+b.2, a.2+b.1)
def mul (a b : W) : W := (a.1*b.1 + a.2*b.2, a.1*b.2 + a.2*b.1)
def sq (a : W) := mul a a

end W

def Valid (B : ℕ) (x : ℝ) (u v : W) (z : ℝ) : Prop :=
  ∃ y y', Dig B x u.1 v.1 y ∧ Dig B x u.2 v.2 y' ∧ z = y-y'

namespace Valid

variable {u v u' v' : W}

theorem const (n : ℕ) : Valid B x (n,0) (n,0) n :=
  ⟨_,_,Dig.const n,Dig.nil,(sub_zero _).symm⟩

theorem var : Valid B x (B,0) (1,0) x :=
  ⟨_,_,Dig.var,Dig.nil,(sub_zero _).symm⟩

theorem add (d : Valid B x u v r) (e : Valid B x u' v' s) :
    Valid B x (u.add u') (v.add v') (r+s) := by
  obtain ⟨r₁,r₂,d₁,d₂,rfl⟩ := d
  obtain ⟨s₁,s₂,e₁,e₂,rfl⟩ := e
  exact ⟨_,_,d₁.add e₁,d₂.add e₂,by ring⟩

theorem sub (d : Valid B x u v r) (e : Valid B x u' v' s) :
    Valid B x (u.sub u') (v.sub v') (r-s) := by
  obtain ⟨r₁,r₂,d₁,d₂,rfl⟩ := d
  obtain ⟨s₁,s₂,e₁,e₂,rfl⟩ := e
  exact ⟨_,_,d₁.add e₂,d₂.add e₁,by ring⟩

theorem mul (d : Valid B x u v r) (e : Valid B x u' v' s) :
    Valid B x (u.mul u') (v.mul v') (r*s) := by
  obtain ⟨r₁,r₂,d₁,d₂,rfl⟩ := d
  obtain ⟨s₁,s₂,e₁,e₂,rfl⟩ := e
  exact ⟨_,_,(d₁.mul e₁).add (d₂.mul e₂),(d₁.mul e₂).add (d₂.mul e₁),by ring⟩

theorem sq (d : Valid B x u v r) : Valid B x u.sq v.sq (r^2) := by
  simpa only [pow_two] using d.mul d

theorem zero (d : Valid B x u v r) (h : v.1 < B ∧ v.2 < B ∧ u.1=u.2) : r=0 := by
  obtain ⟨_,_,p,q,rfl⟩ := d
  exact sub_eq_zero.mpr (p.unique q h.1 h.2.1 h.2.2)

end Valid

end Isolated.FiniteCert
