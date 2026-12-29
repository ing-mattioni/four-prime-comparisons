module
public import Level23.Local

/-! Cubic symbols for a rational prime, using the quotient by conjugation. -/
@[expose] public section
noncomputable section
namespace Level23.Eisenstein.Local
variable {K : Type*} [Field K] {w : K}

def basis (p : ℕ) (w : K) := if p%3=1 then w else w^2

theorem basis_primitive (p : ℕ) (hw : IsPrimitiveRoot w 3) :
    IsPrimitiveRoot (basis p w) 3 := by
  unfold basis
  split
  · exact hw
  · exact hw.pow_of_coprime 2 (by decide)

theorem power_add (hw : IsPrimitiveRoot w 3) (a b : ZMod 3) :
    w^(a+b).val = w^a.val * w^b.val := by
  rw [ZMod.val_add,← pow_add]
  simpa only [← hw.eq_orderOf] using pow_mod_orderOf w (a.val+b.val)

theorem power_inj (hw : IsPrimitiveRoot w 3) {a b : ZMod 3} :
    w^a.val = w^b.val ↔ a=b := by
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]⟩
  have he := hw.pow_inj a.val_lt b.val_lt h
  exact ZMod.val_injective 3 he

theorem power_zero (hw : IsPrimitiveRoot w 3) {a : ZMod 3} :
    w^a.val = 1 ↔ a=0 := by
  simpa using (power_inj hw (a:=a) (b:=0))

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {a b : ℤ}

theorem stable_eval (hw : IsPrimitiveRoot w 3) (h3 : p ≠ 3) (a b : ℤ) :
    Stable p ((a:K)+w*b) ((a:K)+w^2*b) := by
  have hf (n : ℤ) : (n:K)^p = n := by
    simpa only [map_intCast] using fixed_map (ZMod.castHom (m:=p) dvd_rfl K) (n:ℤ)
  have he := pow_mod_orderOf w p
  rw [← hw.eq_orderOf] at he
  unfold Stable
  rw [add_pow_char,add_pow_char,mul_pow,mul_pow,← pow_mul w 2 p,mul_comm 2 p,pow_mul,hf,hf,← he]
  rcases three_cases h3 with h|h
  · rw [if_pos h,h,pow_one]; exact ⟨rfl,rfl⟩
  · have hh : (w^2)^2=w := by
      rw [← pow_mul,show 2*2=3+1 by decide,pow_succ,hw.pow_eq_one,one_mul]
    rw [if_neg (by omega),h,hh]
    exact ⟨rfl,rfl⟩

theorem eval_ne (hw : IsPrimitiveRoot w 3) (hc : IsCoprime (norm a b) (p:ℤ)) :
    (a:K)+w*b ≠ 0 ∧ (a:K)+w^2*b ≠ 0 := by
  have he : (norm a b:K) = ((a:K)+w*b)*((a:K)+w^2*b) := by
    unfold norm; push_cast
    linear_combination -(a:K)*b*root_eq hw - (b:K)^2*hw.pow_eq_one
  have ht := int_ne (K:=K) hc
  rwa [he,mul_ne_zero_iff] at ht

theorem exponent_exists (hw : IsPrimitiveRoot w 3) (h3 : p ≠ 3)
    (hc : IsCoprime (norm a b) (p:ℤ)) :
    ∃ r : ZMod 3, (basis p w)^r.val = quotient w a b ^ (size p/3) := by
  obtain ⟨hx,hy⟩ := eval_ne hw hc
  have hh : (quotient w a b ^ (size p/3))^3 = 1 := by
    rw [← pow_mul,mul_comm,Nat.mul_div_cancel' (size_dvd h3)]
    exact (stable_eval hw h3 a b).ratio hx hy
  obtain ⟨i,hi,he⟩ := (basis_primitive p hw).eq_pow_of_pow_eq_one hh
  exact ⟨i, by rw [ZMod.val_natCast_of_lt hi,he]⟩

abbrev Over (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

def omegaRoot (h3 : p ≠ 3) : Over p := Classical.choose (root_exists (K:=Over p) h3)

theorem primitive (h3 : p ≠ 3) : IsPrimitiveRoot (omegaRoot h3) 3 :=
  Classical.choose_spec (root_exists (K:=Over p) h3)

def symbol (p : ℕ) (a b : ℤ) : ZMod 3 :=
  if hp : Nat.Prime p then
    letI : Fact p.Prime := ⟨hp⟩
    if h3 : p ≠ 3 then
      if hc : IsCoprime (norm a b) (p:ℤ) then
        Classical.choose (exponent_exists (primitive h3) h3 hc)
      else 0
    else 0
  else 0

theorem spec (h3 : p ≠ 3) (hc : IsCoprime (norm a b) (p:ℤ)) :
    (basis p (omegaRoot h3))^(symbol p a b).val =
      quotient (omegaRoot h3) a b ^ (size p/3) := by
  unfold symbol
  rw [dif_pos hp.out]
  simp only [dif_pos h3,dif_pos hc]
  exact Classical.choose_spec (exponent_exists (primitive h3) h3 hc)

theorem trivial_iff (h3 : p ≠ 3) (hc : IsCoprime (norm a b) (p:ℤ)) :
    symbol p a b = 0 ↔ quotient (omegaRoot h3) a b ^ (size p/3) = 1 := by
  rw [← spec h3 hc,power_zero (basis_primitive _ (primitive h3))]

theorem local_test (hp3 : 3 < p) (x y : ℤ) (hc : IsCoprime (x^2+3*y^2) (p:ℤ))
    (hz : ∃ z : ZMod p, (x:ZMod p)^2 + 3*(y:ZMod p)^2 = z^3) :
    PairCube (x:ZMod p) (y:ZMod p) ↔ symbol p (x+y) (2*y) = 0 := by
  have h3 : p ≠ 3 := by omega
  have hh : IsCoprime (norm (x+y) (2*y)) (p:ℤ) := by
    rwa [show norm (x+y) (2*y) = x^2+3*y^2 by unfold norm; ring]
  exact (euler (primitive h3) hp3 x y hc hz).trans (trivial_iff h3 hh).symm

end Level23.Eisenstein.Local
