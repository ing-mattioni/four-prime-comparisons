module
public import Level23.Jacobi

/-!
A finite-field cube criterion in the quadratic algebra, including the split case.
We use two evaluations in an algebraically closed overfield and descend
their coefficients using Frobenius.
-/
@[expose] public section
namespace Level23.Eisenstein.Local
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]

def size (p : ℕ) := if p % 3 = 1 then p-1 else p+1

/-- Frobenius fixes the evaluations separately or interchanges them. -/
def Stable (p : ℕ) (x y : K) :=
  if p % 3 = 1 then x^p = x ∧ y^p = y else x^p = y ∧ y^p = x

theorem Stable.ratio {x y : K} (h : Stable p x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x/y)^size p = 1 := by
  unfold Stable at h
  unfold size
  split at h
  next he =>
    rw [if_pos he]
    apply mul_right_cancel₀ (div_ne_zero hx hy)
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, one_mul, div_pow, h.1, h.2]
  next he =>
    rw [if_neg he,pow_succ,div_pow,h.1,h.2]
    field_simp

theorem descend_ratio [IsAlgClosed K] {x y z : K} (h : Stable p x y)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z^3 = x*y) (hf : z^p = z)
    (hd : 3 ∣ size p) (ht : (x/y)^(size p/3) = 1) :
    ∃ a b : K, a^3 = x ∧ b^3 = y ∧ Stable p a b := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (x/y) (by decide : 0 < 3)
  have hn : r ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide)] at hr
    exact div_ne_zero hx hy hr.symm
  have hm : r^size p = 1 := by
    calc
      _ = r^(3*(size p/3)) := by rw [Nat.mul_div_cancel' hd]
      _ = 1 := by rw [pow_mul,hr,ht]
  refine ⟨x/(z*r),y*r/z,?_,?_,?_⟩
  · rw [div_pow,mul_pow,hr,hz]
    field_simp
  · rw [div_pow,mul_pow,hr,hz]
    field_simp
  · unfold Stable at h ⊢
    unfold size at hm
    split at h
    next he =>
      rw [if_pos he] at hm ⊢
      have hh : r^p = r := by
        calc
          _ = r^(p-1+1) := by rw [Nat.sub_add_cancel hp.out.one_le]
          _ = r := by rw [pow_succ,hm,one_mul]
      rw [div_pow,div_pow,mul_pow,mul_pow,h.1,h.2,hf,hh]
      exact ⟨rfl,rfl⟩
    next he =>
      rw [if_neg he] at hm ⊢
      have hh : r^p = r⁻¹ := by rw [pow_succ] at hm; exact eq_inv_of_mul_eq_one_left hm
      rw [div_pow,div_pow,mul_pow,mul_pow,h.1,h.2,hf,hh]
      constructor <;> simp [div_eq_mul_inv] <;> ring

variable [CharP K p]

theorem fixed (i : ZMod p →+* K) {x : K} (h : x^p = x) :
    ∃ a : ZMod p, i a = x := by
  obtain ⟨n,rfl⟩ := (mem_bot_iff_intCast p K).mp
    ((Subfield.mem_bot_iff_pow_eq_self K p).mpr h)
  exact ⟨n,map_intCast i n⟩

omit [CharP K p] in
theorem fixed_map (i : ZMod p →+* K) (x : ZMod p) : i x ^ p = i x := by
  rw [← map_pow,ZMod.pow_card]

def SignFrob (p : ℕ) (s : K) := s^p = if p % 3 = 1 then s else -s

theorem split_pair (i : ZMod p →+* K) {s : K} (hs : SignFrob p s) (x y : ZMod p) :
    Stable p (i x+s*i y) (i x-s*i y) := by
  unfold Stable
  rw [add_pow_char,sub_pow_char,mul_pow,hs,fixed_map i x,fixed_map i y]
  split <;> simp [sub_eq_add_neg]

theorem join_pair (i : ZMod p →+* K) {s a b : K} (hs : SignFrob p s)
    (h2 : (2:K) ≠ 0) (hn : s ≠ 0) (h : Stable p a b) :
    ∃ u v : ZMod p, i u+s*i v = a ∧ i u-s*i v = b := by
  have ht : (2:K)^p = 2 := by simpa [map_ofNat] using fixed_map i 2
  have h1 : ((a+b)/2)^p=(a+b)/2 := by
    rw [div_pow,add_pow_char,ht]
    unfold Stable at h
    split at h <;> rw [h.1,h.2] ; ring
  have h3 : ((a-b)/(2*s))^p=(a-b)/(2*s) := by
    rw [div_pow,sub_pow_char,mul_pow,ht,hs]
    unfold Stable at h
    split at h
    next he => rw [if_pos he,h.1,h.2]
    next he => rw [if_neg he,h.1,h.2]; field_simp; ring
  obtain ⟨u,hu⟩ := fixed i h1
  obtain ⟨v,hv⟩ := fixed i h3
  exact ⟨u,v,by rw [hu,hv]; field_simp; ring,by rw [hu,hv]; field_simp; ring⟩

omit hp [CharP K p] in
theorem expand {s : K} (hs : s^2 = -3) (u v : K) :
    (u+s*v)^3 = (u^3-9*u*v^2) + s*(3*u^2*v-3*v^3) := by
  linear_combination (3*u*v^2+s*v^3)*hs

theorem cube_iff (i : ZMod p →+* K) {s : K} (hs : SignFrob p s)
    (h2 : (2:K) ≠ 0) (hn : s ≠ 0) (he : s^2 = -3) (x y : ZMod p) :
    PairCube x y ↔ ∃ a b : K, a^3 = i x+s*i y ∧ b^3 = i x-s*i y ∧ Stable p a b := by
  have he' : (-s)^2 = -3 := by rw [neg_sq,he]
  constructor
  · rintro ⟨u,v,rfl,rfl⟩
    refine ⟨_,_,?_,?_,split_pair i hs u v⟩
    · rw [expand he]; simp only [map_sub,map_mul,map_pow,map_ofNat]
    · rw [sub_eq_add_neg, ← neg_mul,expand he']; simp only [map_sub,map_mul,map_pow,map_ofNat]; ring
  · rintro ⟨a,b,ha,hb,h⟩
    obtain ⟨u,v,rfl,rfl⟩ := join_pair i hs h2 hn h
    rw [expand he] at ha
    rw [sub_eq_add_neg, ← neg_mul,expand he'] at hb
    refine ⟨u,v,i.injective ?_,i.injective ?_⟩
    · simp only [map_sub,map_mul,map_pow,map_ofNat]
      apply mul_left_cancel₀ h2
      linear_combination ha+hb
    · simp only [map_sub,map_mul,map_pow,map_ofNat]
      apply mul_left_cancel₀ (mul_ne_zero h2 hn)
      linear_combination ha-hb

theorem criterion [IsAlgClosed K] (i : ZMod p →+* K) {s : K} (hs : SignFrob p s)
    (h2 : (2:K) ≠ 0) (hn : s ≠ 0) (he : s^2 = -3) (hd : 3 ∣ size p)
    {x y z : ZMod p} (hz : x^2+3*y^2 = z^3) (hz0 : z ≠ 0) :
    PairCube x y ↔ ((i x+s*i y)/(i x-s*i y))^(size p/3) = 1 := by
  have hnorm : (i z)^3 = (i x+s*i y)*(i x-s*i y) := by
    rw [← map_pow,← hz]; simp only [map_add,map_mul,map_pow,map_ofNat]
    linear_combination (i y)^2*he
  have hz' : (i z)^3 ≠ 0 := pow_ne_zero _ (fun h ↦ hz0 (i.injective (h.trans (map_zero i).symm)))
  rw [hnorm] at hz'
  rw [cube_iff i hs h2 hn he]
  constructor
  · rintro ⟨a,b,ha,hb,hab⟩
    rw [← ha,← hb,← div_pow,← pow_mul,Nat.mul_div_cancel' hd]
    rw [← ha,← hb] at hz'
    exact hab.ratio (fun h ↦ hz' (by simp [h])) (fun h ↦ hz' (by simp [h]))
  · exact descend_ratio (split_pair i hs x y) (left_ne_zero_of_mul hz')
      (right_ne_zero_of_mul hz') hnorm (fixed_map i z) hd

theorem three_cases (h3 : p ≠ 3) : p%3=1 ∨ p%3=2 := by
  have hn : ¬ 3 ∣ p := fun h ↦ h3
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp.out).mp h).symm
  omega

theorem size_dvd (h3 : p ≠ 3) : 3 ∣ size p := by
  have := three_cases h3
  unfold size; split <;> omega

omit hp [CharP K p] in
theorem root_eq {w : K} (hw : IsPrimitiveRoot w 3) : w^2+w+1=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hw.ne_one (by decide)))
  linear_combination hw.pow_eq_one

theorem sign_root {w : K} (hw : IsPrimitiveRoot w 3) (h3 : p ≠ 3) :
    SignFrob p (1+2*w) := by
  have h2 : (2:K)^p = 2 := by
    simpa [one_add_one_eq_two] using (add_pow_char (1:K) 1 p)
  unfold SignFrob
  rw [add_pow_char,one_pow,mul_pow,h2,← pow_mod_orderOf w p,← hw.eq_orderOf]
  rcases three_cases h3 with h|h
  · rw [if_pos h,h,pow_one]
  · rw [if_neg (by omega),h]
    linear_combination 2*root_eq hw

theorem root_exists [IsAlgClosed K] (h3 : p ≠ 3) : ∃ w : K, IsPrimitiveRoot w 3 := by
  haveI : NeZero ((3:ℕ):K) := ⟨fun h ↦ h3
    ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 3)).mp
      ((CharP.cast_eq_zero_iff K p 3).mp h))⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot K 3

omit hp [CharP K p] in
def quotient (w : K) (a b : ℤ) := ((a:K)+w*b)/((a:K)+w^2*b)

theorem int_ne {n : ℤ} (hc : IsCoprime n (p:ℤ)) : (n:K) ≠ 0 := by
  obtain ⟨a,b,h⟩ := hc
  intro hz
  have he := congrArg (fun z : ℤ ↦ (z:K)) h
  push_cast at he
  rw [CharP.cast_eq_zero K p,hz] at he
  simp at he

/-- A direct form of the prime-local field of Laws, with no symbol hypothesis. -/
theorem euler [IsAlgClosed K] {w : K} (hw : IsPrimitiveRoot w 3)
    (hp3 : 3 < p) (x y : ℤ) (hc : IsCoprime (x^2+3*y^2) (p:ℤ))
    (hz : ∃ z : ZMod p, (x:ZMod p)^2 + 3*(y:ZMod p)^2 = z^3) :
    PairCube (x:ZMod p) (y:ZMod p) ↔ (quotient w (x+y) (2*y))^(size p/3) = 1 := by
  obtain ⟨z,hz⟩ := hz
  have h0 : z ≠ 0 := by
    intro he
    have := int_ne (K:=ZMod p) hc
    push_cast at this
    exact this (hz.trans (by rw [he]; norm_num))
  have hn {q : ℕ} (h : 0 < q) (hl : q < p) : (q:K) ≠ 0 :=
    fun ht ↦ (not_le_of_gt hl) (Nat.le_of_dvd h ((CharP.cast_eq_zero_iff K p q).mp ht))
  have h2 : (2:K) ≠ 0 := by exact_mod_cast hn (q:=2) (by decide) (by omega)
  have he : (1+2*w)^2 = -3 := by linear_combination 4*root_eq hw
  have hs : 1+2*w ≠ 0 := by
    intro hh
    rw [hh] at he
    have h3 : (3:K) ≠ 0 := by exact_mod_cast hn (q:=3) (by decide) hp3
    simp [h3] at he
  let i := ZMod.castHom (m:=p) dvd_rfl K
  rw [criterion i (sign_root hw (by omega : p ≠ 3)) h2 hs he (size_dvd (by omega)) hz h0]
  have hq : quotient w (x+y) (2*y) =
      (i (x:ZMod p)+(1+2*w)*i (y:ZMod p))/(i (x:ZMod p)-(1+2*w)*i (y:ZMod p)) := by
    unfold quotient
    rw [map_intCast,map_intCast]
    push_cast
    congr 1
    · ring
    · linear_combination 2*(y:K)*root_eq hw
  rw [hq]

end Level23.Eisenstein.Local
