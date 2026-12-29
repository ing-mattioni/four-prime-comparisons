module
public import Mathlib

/-! Discriminant −23 forces representations of p and 2p onto two rational lines. -/
@[expose] public section
namespace Level23.Rays
variable {p : ℕ} [hp : Fact p.Prime] {a b x y u v : ℤ}

private theorem short (h : x^2+x*y+6*y^2 = a*p)
    (k : u^2+u*v+6*v^2 = b*p) (hab : a*b ≤ 4)
    (hd : (p:ℤ) ∣ x*v-y*u) : x*v-y*u = 0 := by
  obtain ⟨d,hd⟩ := hd
  rw [hd]
  by_contra hn
  have hd1 : 1 ≤ d^2 := by
    have : d ≠ 0 := right_ne_zero_of_mul hn
    have := sq_pos_of_ne_zero this
    omega
  have hL : (2*x*u+x*v+y*u+12*y*v)^2 + 23*(x*v-y*u)^2 =
      4*(a*b)*(p:ℤ)^2 := by
    linear_combination 4*(u^2+u*v+6*v^2)*h + 4*(a*p)*k
  rw [hd, mul_pow] at hL
  have hpos : (0:ℤ) < p := by exact_mod_cast hp.out.pos
  nlinarith only [hL, sq_nonneg (2*x*u+x*v+y*u+12*y*v), pow_pos hpos 2,
    mul_le_mul_of_nonneg_left hd1 (sq_nonneg (p:ℤ)),
    mul_le_mul_of_nonneg_right hab (sq_nonneg (p:ℤ))]

theorem rays (h : x^2+x*y+6*y^2 = a*p)
    (k : u^2+u*v+6*v^2 = b*p) (hab : a*b ≤ 4) :
    x*v-y*u = 0 ∨ x*v+y*u+y*v = 0 := by
  have hd : (p:ℤ) ∣ (x*v-y*u)*(x*v+y*u+y*v) := by
    refine ⟨a*v^2-b*y^2, ?_⟩
    linear_combination v^2*h - y^2*k
  rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd hd with h1|h2
  · exact Or.inl (short h k hab h1)
  · have kk : (-u-v)^2+(-u-v)*v+6*v^2 = b*p := by linear_combination k
    rw [show x*v+y*u+y*v = x*v-y*(-u-v) by ring] at h2 ⊢
    exact Or.inr (short h kk hab h2)

private theorem distinct (h : x^2+x*y+6*y^2 = 1*p)
    (k : u^2+u*v+6*v^2 = 2*p) (hd : x*v-y*u = 0) : False := by
  have hL : (2*x*u+x*v+y*u+12*y*v)^2 + 23*(x*v-y*u)^2 =
      8*(p:ℤ)^2 := by
    linear_combination 4*(u^2+u*v+6*v^2)*h + 4*(p:ℤ)*k
  rw [hd, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hL
  have hh : (p:ℤ) ∣ (2*x*u+x*v+y*u+12*y*v)^2 := by
    rw [hL]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  obtain ⟨d, he⟩ := (Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow hh
  rw [he, mul_pow, mul_comm (8:ℤ)] at hL
  have hne : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h8 := mul_left_cancel₀ (pow_ne_zero 2 hne) hL
  have : d ≤ -3 ∨ d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d := by omega
  rcases this with hh|hh|hh|hh|hh|hh|hh <;> nlinarith only [h8,hh]

theorem disjoint (h : x^2+x*y+6*y^2 = (p:ℤ))
    (k : 2*u^2+u*v+3*v^2 = (p:ℤ)) : False := by
  have h' : x^2+x*y+6*y^2 = 1*p := by simpa
  have k' : (2*u)^2+(2*u)*v+6*v^2 = 2*p := by linear_combination 2*k
  rcases rays h' k' (by decide) with hd|hd
  · exact distinct h' k' hd
  · have k'' : (-(2*u)-v)^2+(-(2*u)-v)*v+6*v^2 = 2*p := by linear_combination k'
    exact distinct h' k'' (by linear_combination hd)

theorem same (h : x^2+x*y+6*y^2 = a*p)
    (k : u^2+u*v+6*v^2 = a*p) (ha : a ≠ 0) (hy : y ≠ 0) (hd : x*v-y*u = 0) :
    (u = x ∧ v = y) ∨ (u = -x ∧ v = -y) := by
  have he : a*p*(v^2-y^2) = 0 := by
    linear_combination (x*v+y*u+y*v)*hd - v^2*h + y^2*k
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero ha hn))) with hv|hv
  · refine Or.inl ⟨mul_left_cancel₀ hy ?_,hv⟩
    rw [hv] at hd
    linear_combination -hd
  · refine Or.inr ⟨mul_left_cancel₀ hy ?_,hv⟩
    rw [hv] at hd
    linear_combination -hd

theorem q1_lines (h : x^2+x*y+6*y^2 = (p:ℤ))
    (k : u^2+u*v+6*v^2 = (p:ℤ)) (hy : y ≠ 0) :
    ((u = x ∧ v = y) ∨ (u = -x ∧ v = -y)) ∨
    ((u = -x-y ∧ v = y) ∨ (u = x+y ∧ v = -y)) := by
  have h' : x^2+x*y+6*y^2 = 1*p := by simpa
  have k' : u^2+u*v+6*v^2 = 1*p := by simpa
  rcases rays h' k' (by decide) with hd|hd
  · exact Or.inl (same h' k' one_ne_zero hy hd)
  · have k'' : (-u-v)^2+(-u-v)*v+6*v^2 = 1*p := by linear_combination k'
    have := same h' k'' one_ne_zero hy (by linear_combination hd)
    omega

omit hp in
theorem q2_odd (h : 2*x^2+x*y+3*y^2 = (p:ℤ)) (hodd : Odd p) : Odd y := by
  by_contra hn
  obtain ⟨d,rfl⟩ := Int.not_odd_iff_even.mp hn
  obtain ⟨z,hz⟩ := hodd
  rw [hz] at h
  push_cast at h
  have : 2*(x^2+x*d+6*d^2) = 2*(z:ℤ)+1 := by linear_combination h
  omega

theorem q2_lines (h : 2*x^2+x*y+3*y^2 = (p:ℤ))
    (k : 2*u^2+u*v+3*v^2 = (p:ℤ)) (hodd : Odd p) :
    (u = x ∧ v = y) ∨ (u = -x ∧ v = -y) := by
  have hy := q2_odd h hodd
  have hv := q2_odd k hodd
  have h' : (2*x)^2+(2*x)*y+6*y^2 = 2*p := by linear_combination 2*h
  have k' : (2*u)^2+(2*u)*v+6*v^2 = 2*p := by linear_combination 2*k
  rcases rays h' k' (by decide) with hd|hd
  · have := same h' k' (by decide) (by obtain ⟨z,hz⟩ := hy; omega) hd
    omega
  · obtain ⟨d,hd'⟩ := hy.mul hv
    have : 2*(x*v+y*u+d) + 1 = 0 := by linear_combination hd - hd'
    omega
end Level23.Rays
