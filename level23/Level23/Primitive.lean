module
public import Level23.Primary

/-! Coprimality for the two applications of cubic reciprocity. -/
@[expose] public section
namespace Level23.Eisenstein
open Normalize

theorem prime_coprime {q : ℕ} (hq : q.Prime) {n : ℤ} (h : ¬ (q:ℤ) ∣ n) :
    IsCoprime (q:ℤ) n := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  change Nat.Coprime (q:ℤ).natAbs n.natAbs
  rw [Int.natAbs_natCast, hq.coprime_iff_not_dvd]
  exact fun hd ↦ h (Int.natCast_dvd.mpr hd)

variable {p : ℕ} [hp : Fact p.Prime] {k m X Y f l t a b c d u : ℤ}

theorem coprime_p (hp3 : 3 < p) (h101 : p ≠ 101) (hg : Good p k m X Y) :
    IsCoprime (p:ℤ) Y := by
  obtain ⟨he,hk,hm,_⟩ := hg
  have hn {q : ℕ} (hq : q.Prime) (hne : p ≠ q) : IsCoprime (p:ℤ) (q:ℤ) :=
    prime_coprime hp.out fun hd ↦ hne ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp
      (by exact_mod_cast hd))
  have hs : IsCoprime (p:ℤ) (k*m^3) := by
    apply IsCoprime.mul_right
    · rcases hk with rfl|⟨rfl,_⟩
      · exact isCoprime_one_right
      · have ht : IsCoprime (p:ℤ) ((2:ℤ)^3) :=
          (hn (q:=2) (by decide) (by omega)).pow_right
        norm_num at ht
        exact ht
    · apply IsCoprime.pow_right
      rcases hm with rfl|⟨rfl,_⟩
      · exact isCoprime_one_right
      · exact hn (q:=101) (by decide) h101
  apply prime_coprime hp.out
  intro hy
  have hx : (p:ℤ) ∣ X := by
    apply (Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow (n:=2)
    rw [show X^2 = k*m^3*p-23*Y^2 by linarith]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_pow hy (by decide)) _)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  rw [hx,hy] at he
  have hn0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hd : (p:ℤ) ∣ k*m^3 := ⟨x^2+23*y^2,mul_left_cancel₀ hn0 (by linear_combination -he)⟩
  exact (Nat.prime_iff_prime_int.mp hp.out).not_isUnit (hs.isUnit_of_dvd hd)

theorem coprime_norm_y (hp3 : 3 < p) (h101 : p ≠ 101) (hg : Good p k m X Y) :
    IsCoprime (X^2+27*Y^2) Y := by
  rw [show X^2+27*Y^2 = k*m^3*p+Y*(4*Y) by linear_combination hg.1]
  apply IsCoprime.add_mul_left_left
  refine IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) (coprime_p hp3 h101 hg)
  · rcases hg.2.1 with h|⟨h,_,⟨y,hy⟩⟩
    · rw [h]; exact isCoprime_one_left
    · rw [h,show (8:ℤ)=2^3 by decide]
      exact (prime_coprime (q:=2) (by decide) (by omega)).pow_left
  · apply IsCoprime.pow_left
    rcases hg.2.2.1 with h|⟨h,hy⟩
    · rw [h]; exact isCoprime_one_left
    · rw [h]
      exact prime_coprime (q:=101) (by decide) hy

theorem Data.factor (h : Data k X Y f l t a b c d u) :
    X^2+27*Y^2 = f^2 * norm l (-3*t) := by
  unfold norm
  linear_combination -(f*l+X-3*Y+3*(f*t))*h.first - (3*(X-3*Y)+9*(f*t+2*Y))*h.second

theorem Data.norm_dvd (h : Data k X Y f l t a b c d u) :
    norm c d ∣ X^2+27*Y^2 := by
  rw [h.factor, ← h.rotate.norm_eq]
  exact dvd_mul_of_dvd_right h.strip.norm_dvd _

theorem Data.at_two_y (h : Data k X Y f l t a b c d u)
    (hp3 : 3 < p) (h101 : p ≠ 101) (hg : Good p k m X Y) :
    IsCoprime (norm c d) (2*Y) := by
  apply IsCoprime.mul_right
  · rw [← h.rotate.norm_eq]
    exact ((prime_coprime (q:=2) (by decide) h.odd).symm).of_isCoprime_of_dvd_left h.strip.norm_dvd
  · exact (coprime_norm_y hp3 h101 hg).of_isCoprime_of_dvd_left h.norm_dvd

omit hp in
theorem Data.congruence (h : Data k X Y f l t a b c d u) (hg : Good p k m X Y) :
    norm c d ∣ (2*Y)^2 - (- (f*m))^3*(p:ℤ) := by
  have hf : f^3 = k := by
    rw [h.scale]
    rcases hg.2.1 with h1|⟨h1,_⟩ <;> rw [h1] <;> decide
  rw [show (2*Y)^2 - (-(f*m))^3*(p:ℤ) = X^2+27*Y^2 by
        linear_combination -hg.1 + (m^3*p)*hf]
  exact h.norm_dvd

theorem Data.coprime_denoms (h : Data k X Y f l t a b c d u)
    (hp3 : 3 < p) (h101 : p ≠ 101) (hg : Good p k m X Y) :
    IsCoprime (norm c d) (-(f*m)) ∧ IsCoprime (norm c d) (p:ℤ) := by
  have hc : IsCoprime (norm c d) ((2*Y)^2) := (h.at_two_y hp3 h101 hg).pow_right
  obtain ⟨q,hq⟩ := h.congruence hg
  have hd := hc.add_mul_left_right (-q)
  rw [show (2*Y)^2+norm c d * -q = (-(f*m))^3*(p:ℤ) by linear_combination hq,
      IsCoprime.mul_right_iff, IsCoprime.pow_right_iff (by decide : 0 < 3)] at hd
  exact hd

end Level23.Eisenstein
