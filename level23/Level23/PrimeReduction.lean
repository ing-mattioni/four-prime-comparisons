module
public import Level23.RationalSymbol

/-! Reduction from composite primary Eisenstein integers to prime norm.
The lattice argument specializes the shear from Level23.Reduction to
discriminant −3. -/
@[expose] public section
namespace Level23.Eisenstein

theorem reduce_three (n a b c x y : ℤ)
    (ha : 0 < a) (hD : 4*a*c-b^2=3) (hr : a*x^2+b*x*y+c*y^2=n) :
    ∃ u v : ℤ, norm u v=n := by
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
  have hD' : 4*a*C-B^2=3 := by
    dsimp [B,C]
    linear_combination hD
  have hr' : a*u^2+B*u*y+C*y^2=n := by
    dsimp [u,B,C]
    linear_combination hr
  by_cases h : C < a
  · have hc : 0 < C := by
      by_contra! hle
      nlinarith only [hD', sq_nonneg B, mul_nonpos_of_nonneg_of_nonpos ha.le hle]
    exact reduce_three n C B a y u hc (by linear_combination hD')
      (by linear_combination hr')
  · have h1 : 0 ≤ (a-B)*(a+B) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ a*(C-a) := mul_nonneg ha.le (by omega)
    have he : a = 1 := by nlinarith only [h1,h2,hD',ha]
    subst a
    have hh : B = 1 ∨ B = -1 := by
      have hB : B ≠ 0 := by intro hb0; rw [hb0] at hD'; norm_num at hD'; omega
      omega
    rcases hh with hB|hB <;> rw [hB] at hD' hr' <;> norm_num at hD'
    · exact ⟨u,-y,by unfold norm; rw [show C=1 by omega] at hr'; linear_combination hr'⟩
    · exact ⟨u,y,by unfold norm; rw [show C=1 by omega] at hr'; linear_combination hr'⟩
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).mpr h

variable {q : ℕ} [hq : Fact q.Prime] {a b u v : ℤ}

theorem prime_rep (hd : (q:ℤ) ∣ norm a b) (hb : ¬ (q:ℤ) ∣ b) (h3 : q ≠ 3) :
    ∃ u v : ℤ, norm u v = q ∧ (3:ℤ) ∣ v ∧ ¬ (3:ℤ) ∣ u := by
  have hb' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp hb
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
  unfold norm at he
  push_cast at he
  let t : ZMod q := -(a:ZMod q)/b
  have ht : t^2+t+1 = 0 := by
    unfold t
    field_simp
    linear_combination he
  let T : ℤ := t.val
  have hh : (q:ℤ) ∣ T^2+T+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [T] using ht
  obtain ⟨c,hc⟩ := hh
  obtain ⟨x,y,hxy⟩ := reduce_three q q (2*T+1) c 1 0
    (by exact_mod_cast hq.out.pos) (by linear_combination -4*hc) (by ring)
  have hn : ¬ (3:ℤ) ∣ x+y := by
    intro ht'
    have hq3 : (3:ℤ) ∣ (q:ℤ) := by
      rw [← hxy,show norm x y = (x+y)^2-3*x*y by unfold norm; ring]
      exact dvd_sub (dvd_pow ht' (by decide)) (by simp [mul_assoc])
    exact h3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq.out).mp
      (by exact_mod_cast hq3)).symm
  obtain ⟨u,v,j,hr,hv,hu,_⟩ := rotate_exists x y hn
  exact ⟨u,v,hr.norm_eq.symm.trans hxy,hv,hu⟩

theorem norm_mul (a b u v : ℤ) :
    norm (a*u-b*v) (a*v+b*u-b*v) = norm a b * norm u v := by
  unfold norm; ring

theorem division (huv : norm u v = q) (hb : (3:ℤ) ∣ b) (hv : (3:ℤ) ∣ v)
    (h3 : q ≠ 3) (hd : (q:ℤ) ∣ b*u-a*v) :
    ∃ c d : ℤ, a = u*c-v*d ∧ b = u*d+v*c-v*d ∧ (3:ℤ) ∣ d := by
  have hq' := Nat.prime_iff_prime_int.mp hq.out
  let r := a*(u-v)+b*v
  have hr : (q:ℤ) ∣ r := by
    apply hq'.dvd_of_dvd_pow (n:=2)
    rw [show r^2 = norm a b * q + (b*u-a*v)*(r-(b*u-a*v)) by
      rw [← huv]; unfold r norm; ring]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hd _)
  obtain ⟨c,hc⟩ := hr
  obtain ⟨d,hde⟩ := hd
  have hn : (q:ℤ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  unfold r at hc
  unfold norm at huv
  refine ⟨c,d,?_,?_,?_⟩
  · apply mul_left_cancel₀ hn
    linear_combination -a*huv + u*hc - v*hde
  · apply mul_left_cancel₀ hn
    linear_combination -b*huv + (u-v)*hde + v*hc
  · have hh : (3:ℤ) ∣ (q:ℤ)*d := by
      rw [← hde]
      exact dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_right hv _)
    rcases (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_or_dvd hh with h|h
    · exact (h3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq.out).mp
        (by exact_mod_cast h)).symm).elim
    · exact h

theorem primary_factor (hd : (q:ℤ) ∣ norm a b) (hb : (3:ℤ) ∣ b)
    (hn : ¬ (q:ℤ) ∣ b) (h3 : q ≠ 3) :
    ∃ u v c d : ℤ, norm u v = q ∧ (3:ℤ) ∣ v ∧ (3:ℤ) ∣ d ∧
      a = u*c-v*d ∧ b = u*d+v*c-v*d := by
  obtain ⟨u,v,huv,hv,_⟩ := prime_rep hd hn h3
  have hh : (q:ℤ) ∣ (b*u-a*v)*(b*(u-v)+a*v) := by
    rw [show (b*u-a*v)*(b*(u-v)+a*v) = b^2*norm u v - v^2*norm a b by unfold norm; ring,huv]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd _)
  rcases (Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd hh with h|h
  · obtain ⟨c,d,ha,hb',hd'⟩ := division huv hb hv h3 h
    exact ⟨u,v,c,d,huv,hv,hd',ha,hb'⟩
  · have he : norm (u-v) (-v) = q := by rw [← huv]; unfold norm; ring
    have hv' : (3:ℤ) ∣ -v := dvd_neg.mpr hv
    obtain ⟨c,d,ha,hb',hd'⟩ := division he hb hv' h3 (by simpa using h)
    exact ⟨u-v,-v,c,d,he,hv',hd',ha,hb'⟩

end Level23.Eisenstein
