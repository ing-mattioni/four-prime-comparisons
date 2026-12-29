module
public import Level23.PrimeSymbol

/-! Elementary character laws at a rational prime. -/
@[expose] public section
namespace Level23.Eisenstein.Local
variable {p : ℕ} [hp : Fact p.Prime] {a b c d : ℤ}

theorem symbol_bad (h3 : p ≠ 3) (hc : ¬ IsCoprime (norm a b) (p:ℤ)) :
    symbol p a b = 0 := by
  unfold symbol
  rw [dif_pos hp.out]
  simp only [dif_pos h3,dif_neg hc]

theorem symbol_two (hc : IsCoprime (norm a b) 2) :
    symbol 2 a b = 0 ↔ (2:ℤ) ∣ b := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let w := omegaRoot (p:=2) (by decide)
  have hw : IsPrimitiveRoot w 3 := primitive _
  have hn : w ≠ w^2 := fun h ↦ (by decide : (1:ℕ) ≠ 2)
    (hw.pow_inj (by decide) (by decide) (by simpa using h))
  have hd := (eval_ne (p:=2) hw hc).2
  rw [trivial_iff (p:=2) (by decide) hc, show size 2/3 = 1 by decide, pow_one]
  change ((a:Over 2)+w*b)/((a:Over 2)+w^2*b) = 1 ↔ _
  rw [div_eq_one_iff_eq hd,add_right_inj,← sub_eq_zero,← sub_mul,mul_eq_zero,
    or_iff_right (sub_ne_zero.mpr hn)]
  let i := ZMod.castHom (m:=2) dvd_rfl (Over 2)
  rw [← map_intCast i, map_eq_zero_iff i i.injective]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd b 2

theorem symbol_rational (h3 : p ≠ 3) (hb : (p:ℤ) ∣ b) : symbol p a b = 0 := by
  by_cases hc : IsCoprime (norm a b) (p:ℤ)
  · have hh : (b:Over p) = 0 := by
      obtain ⟨q,rfl⟩ := hb
      push_cast
      rw [CharP.cast_eq_zero, zero_mul]
    have hn := (eval_ne (primitive h3) hc).1
    simp only [hh,mul_zero,add_zero] at hn
    rw [trivial_iff h3 hc]
    simp [quotient,hh,hn]
  · exact symbol_bad h3 hc

theorem symbol_eq (h3 : p ≠ 3)
    (hc : IsCoprime (norm a b) (p:ℤ) ↔ IsCoprime (norm c d) (p:ℤ))
    (h : IsCoprime (norm c d) (p:ℤ) →
      quotient (omegaRoot h3) a b ^ (size p/3) =
      quotient (omegaRoot h3) c d ^ (size p/3)) :
    symbol p a b = symbol p c d := by
  by_cases hn : IsCoprime (norm c d) (p:ℤ)
  · rw [← power_inj (basis_primitive _ (primitive h3)), spec h3 (hc.mpr hn),spec h3 hn,h hn]
  · rw [symbol_bad h3 (mt hc.mp hn),symbol_bad h3 hn]

theorem symbol_scale (h3 : p ≠ 3) {r : ℤ} (hr : IsCoprime r (p:ℤ)) (a b : ℤ) :
    symbol p (r*a) (r*b) = symbol p a b := by
  apply symbol_eq h3
  · rw [show norm (r*a) (r*b) = r^2*norm a b by unfold norm; ring,
        IsCoprime.mul_left_iff,and_iff_right (hr.pow_left (m:=2))]
  · intro _
    have hn := int_ne (K:=Over p) hr
    congr 1
    unfold quotient
    push_cast
    rw [mul_left_comm _ (r:Over p) (b:Over p),mul_left_comm _ (r:Over p) (b:Over p),
      ← mul_add,← mul_add,mul_div_mul_left _ _ hn]

theorem symbol_s (h3 : p ≠ 3) (a b : ℤ) :
    symbol p (a-2*b) (2*a-b) = symbol p a b := by
  have hc : IsCoprime 3 (p:ℤ) := prime_coprime (q:=3) (by decide) fun hd ↦ h3
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp.out).mp
      (by exact_mod_cast hd)).symm
  apply symbol_eq h3
  · rw [show norm (a-2*b) (2*a-b) = 3*norm a b by unfold norm; ring,
        IsCoprime.mul_left_iff,and_iff_right hc]
  · intro _
    let w := omegaRoot h3
    have hw : IsPrimitiveRoot w 3 := primitive _
    have hs : 1+2*w ≠ 0 := by
      have hh : (1+2*w)^2 = -3 := by linear_combination 4*root_eq hw
      have hn : (3:Over p) ≠ 0 := by simpa using int_ne (K:=Over p) hc
      intro hz
      simp [hz,hn] at hh
    have he : quotient w (a-2*b) (2*a-b) = -quotient w a b := by
      unfold quotient
      push_cast
      rw [show (a:Over p)-2*b+w*(2*a-b)=(1+2*w)*(a+w*b) by
            linear_combination -2*(b:Over p)*root_eq hw,
          show (a:Over p)-2*b+w^2*(2*a-b)=(1+2*w)*(-(a+w^2*b)) by
            linear_combination 2*(a:Over p)*root_eq hw + 2*(b:Over p)*hw.pow_eq_one,
          mul_div_mul_left _ _ hs,div_neg]
    change quotient w _ _ ^ _ = quotient w _ _ ^ _
    rw [he]
    rcases hp.out.eq_two_or_odd with h|h
    · have h2 : (2:Over p) = 0 := by
        simpa [h] using (CharP.cast_eq_zero (Over p) p)
      have ht : ∀ z : Over p, -z = z := fun z ↦ neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,h2,zero_mul])
      rw [ht]
    · have hh : Even (size p/3) := by
        rw [Nat.even_iff]
        have := three_cases h3
        unfold size; split <;> omega
      exact hh.neg_pow _

theorem phase_prime (h3 : p ≠ 3) :
    phase p = if p%3=1 then (2:ZMod 3)*((size p/3 : ℕ):ZMod 3) else ((size p/3 : ℕ):ZMod 3) := by
  let k := size p/3
  have hd : 3*k = size p := Nat.mul_div_cancel' (size_dvd h3)
  unfold phase
  split
  next h =>
    rw [size, if_pos h] at hd
    have he : (p:ℤ) = 3*k+1 := by omega
    rw [show ((p:ℤ)^2-1)/3 = (3*k+2)*(k:ℤ) by rw [he]; ring_nf; omega]
    push_cast
    rw [show (3:ZMod 3)=0 by decide,zero_mul,zero_add]
  next h =>
    rw [size,if_neg h] at hd
    have he : (p:ℤ) = 3*k-1 := by omega
    rw [show ((p:ℤ)^2-1)/3 = (3*k-2)*(k:ℤ) by rw [he]; ring_nf; omega]
    push_cast
    rw [show (3:ZMod 3)=0 by decide,zero_mul,show (0:ZMod 3)-2=1 by decide,one_mul]

theorem basis_phase {K : Type*} [Field K] {w : K} (hw : IsPrimitiveRoot w 3) (h3 : p ≠ 3) :
    basis p w ^ (phase p).val = (w^2)^(size p/3) := by
  have hh (z : K) (hz : IsPrimitiveRoot z 3) (e : ℕ) :
      z^((e:ZMod 3).val) = z^e := by
    rw [ZMod.val_natCast]
    simpa only [← hz.eq_orderOf] using pow_mod_orderOf z e
  rw [phase_prime h3]
  unfold basis
  split
  · rw [← Nat.cast_ofNat (R:=ZMod 3) (n:=2),← Nat.cast_mul,hh w hw,pow_mul]
  · exact hh _ (hw.pow_of_coprime 2 (by decide)) _

theorem symbol_omega (h3 : p ≠ 3) (hc : IsCoprime (norm a b) (p:ℤ)) :
    symbol p (-b) (a-b) = symbol p a b + phase p := by
  have hd : IsCoprime (norm (-b) (a-b)) (p:ℤ) := by
    rwa [show norm (-b) (a-b) = norm a b by unfold norm; ring]
  let w := omegaRoot h3
  have hw : IsPrimitiveRoot w 3 := primitive _
  have hn := hw.ne_zero (by decide)
  have he : quotient w (-b) (a-b) = quotient w a b * w^2 := by
    unfold quotient
    push_cast
    rw [show -(b:Over p)+w*(a-b)=w*(a+w*b) by
          linear_combination -(b:Over p)*root_eq hw,
        show -(b:Over p)+w^2*(a-b)=w^2*(a+w^2*b) by
          linear_combination -(b:Over p)*root_eq hw - (b:Over p)*w*hw.pow_eq_one,
        mul_div_mul_comm,show w/w^2=w^2 by
          rw [div_eq_iff (pow_ne_zero 2 hn)]
          linear_combination -w*hw.pow_eq_one]
    ring
  rw [← power_inj (basis_primitive _ hw),power_add (basis_primitive _ hw),
      spec h3 hd,spec h3 hc,basis_phase hw h3,← mul_pow]
  exact congrArg (fun z ↦ z^(size p/3)) he

end Level23.Eisenstein.Local
