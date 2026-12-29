module
public import Mathlib

/-!
Reduction of integral forms of discriminant −23. This proves existence
of a representation for each split prime, including the small prime 2.
The argument also works at the ramified prime 23.
-/

@[expose] public section
namespace Level23

private theorem reduced_cases (a b c : ℤ)
    (ha : 0 < a) (hl : -a ≤ b) (hu : b ≤ a) (hc : a ≤ c)
    (hD : 4*a*c-b^2=23) :
    ((a = 1 ∧ c = 6) ∨ (a = 2 ∧ c = 3)) ∧ (b = 1 ∨ b = -1) := by
  have ha2 : a ≤ 2 := by
    have h1 : 0 ≤ (a-b)*(a+b) :=
      mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ a*(c-a) := mul_nonneg ha.le (by omega)
    by_contra! h
    have h3 : 0 ≤ (a-3)*(a+3) := mul_nonneg (by omega) (by omega)
    nlinarith only [h1,h2,h3,hD]
  interval_cases a <;> interval_cases b <;> norm_num at hD ⊢ <;> omega

/-- Shear to put the middle coefficient in the centered interval.
Swapping variables then strictly decreases the leading coefficient
unless the form is reduced. Reflections absorb the sign of the middle term. -/
theorem reduce_discriminant_23 (n a b c x y : ℤ)
    (ha : 0 < a) (hD : 4*a*c-b^2=23) (hr : a*x^2+b*x*y+c*y^2=n) :
    (∃ u v : ℤ, u^2+u*v+6*v^2=n) ∨ (∃ u v : ℤ, 2*u^2+u*v+3*v^2=n) := by
  let k := (b+a)/(2*a)
  let B := b-2*a*k
  let C := a*k^2-b*k+c
  let u := x+k*y
  have hb : -a ≤ B ∧ B ≤ a := by
    have hpos : 0 < 2*a := by omega
    have he := Int.ediv_mul_add_emod (b+a) (2*a)
    have hlo := Int.emod_nonneg (b+a) hpos.ne'
    have hhi := Int.emod_lt_of_pos (b+a) hpos
    dsimp [B,k]
    constructor <;> linarith only [he,hlo,hhi]
  have hD' : 4*a*C-B^2=23 := by
    dsimp [B,C]
    linear_combination hD
  have hr' : a*u^2+B*u*y+C*y^2=n := by
    dsimp [u,B,C]
    linear_combination hr
  by_cases h : C < a
  · have hc : 0 < C := by
      by_contra! hle
      nlinarith only [hD', sq_nonneg B, mul_nonpos_of_nonneg_of_nonpos ha.le hle]
    exact reduce_discriminant_23 n C B a y u hc (by linear_combination hD')
      (by linear_combination hr')
  · obtain ⟨hac,hb'⟩ := reduced_cases a B C ha hb.1 hb.2 (le_of_not_gt h) hD'
    rcases hac with ⟨ha',hc'⟩ | ⟨ha',hc'⟩
    · left
      rcases hb' with hB | hB
      · exact ⟨u,y,by rw [ha',hc',hB] at hr'; linear_combination hr'⟩
      · exact ⟨u,-y,by rw [ha',hc',hB] at hr'; linear_combination hr'⟩
    · right
      rcases hb' with hB | hB
      · exact ⟨u,y,by rw [ha',hc',hB] at hr'; linear_combination hr'⟩
      · exact ⟨u,-y,by rw [ha',hc',hB] at hr'; linear_combination hr'⟩
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).mpr h

/-- A square root of the discriminant gives a form with leading coefficient p.
For odd p, lift a root of X²+X+6 to obtain the odd middle coefficient. -/
theorem represents_of_square (p : ℕ) [hp : Fact p.Prime] (hs : IsSquare (-23 : ZMod p)) :
    (∃ x y : ℤ, x^2+x*y+6*y^2 = (p:ℤ)) ∨
    (∃ x y : ℤ, 2*x^2+x*y+3*y^2 = (p:ℤ)) := by
  by_cases hp2 : p = 2
  · exact Or.inr ⟨1,0,by norm_num [hp2]⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    have := hp.out.two_le
    omega
  obtain ⟨s,hs'⟩ := hs
  let t := (s-1)/2
  have ht : 2*t+1=s := by
    dsimp [t]
    field_simp
    ring
  have ht' : t^2+t+6 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero h2 h2)
    rw [mul_zero]
    calc
      _ = (2*t+1)^2+23 := by ring
      _ = 0 := by rw [ht,sq,← hs']; ring
  let T : ℤ := t.val
  have hd : (p : ℤ) ∣ T^2+T+6 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [T,Int.cast_add,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,
      ZMod.natCast_zmod_val] using ht'
  obtain ⟨c,hc⟩ := hd
  exact reduce_discriminant_23 p p (2*T+1) c 1 0
    (by exact_mod_cast hp.out.pos) (by linear_combination -4*hc) (by ring)

end Level23
