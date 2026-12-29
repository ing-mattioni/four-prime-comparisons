module
public import Level23.Composite
/-! Frobenius on the quotient of two cubic Gauss sums. -/
@[expose] public section
namespace Level23.Eisenstein
open Local
variable {K : Type*} [Field K] {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    [CharP K p] {χ : MulChar (ZMod q) K}

theorem shift_frob (h : IsUnit (p : ZMod q)) (χ : MulChar (ZMod q) K) (ψ : AddChar (ZMod q) K) :
    (χ p)^p * (gaussSum χ ψ)^p = gaussSum (χ^p) ψ := by
  rw [gaussSum_frob p,AddChar.pow_mulShift,← MulChar.pow_apply' _ hp.out.ne_zero]
  simpa only [h.unit_spec] using gaussSum_mulShift (χ^p) ψ h.unit

omit hp hq [CharP K p] in
theorem cubic_square {G : Type*} [Group G] {x : G} (h : x^3 = 1) : x^2=x⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h)

omit hp hq [CharP K p] in
theorem cubic_two {G : Type*} [Group G] {x : G} (h : x^3 = 1) : x^2*x^2=x := by
  rw [← pow_add,show 2+2=3+1 by decide,pow_succ,h,one_mul]

theorem gauss_ratio (h3 : p ≠ 3) (hu : IsUnit (p:ZMod q)) (hχ : χ^3 = 1)
    (ψ : AddChar (ZMod q) K) (hg : gaussSum χ ψ ≠ 0) (hh : gaussSum (χ^2) ψ ≠ 0) :
    (gaussSum χ ψ / gaussSum (χ^2) ψ) ^ size p = (χ p)^p := by
  have ha := shift_frob hu χ ψ
  have hb := shift_frob hu (χ^2) ψ
  rw [MulChar.pow_apply' _ (by decide : (2:ℕ) ≠ 0),← pow_mul,mul_comm 2 p,pow_mul,← pow_mul χ 2 p,
    mul_comm 2 p,pow_mul] at hb
  have he : χ^p = χ^(p%3) := by
    calc
      _ = χ^(p%3+3*(p/3)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,hχ,one_pow,mul_one]
  rw [he] at ha hb
  have hn : (χ (p:ZMod q))^p ≠ 0 := pow_ne_zero p (hu.map χ).ne_zero
  have hr : (gaussSum χ ψ / gaussSum (χ^2) ψ)^p =
      (χ (p:ZMod q))^p * (gaussSum (χ^(p%3)) ψ / gaussSum ((χ^(p%3))^2) ψ) := by
    rw [div_pow,← ha,← hb]
    field_simp
  rcases three_cases h3 with h|h
  · rw [size,if_pos h,pow_sub₀ _ (div_ne_zero hg hh) hp.out.one_le,hr,h,pow_one,pow_one]
    field_simp
  · rw [size,if_neg (by omega),pow_succ,hr,h, pow_two (χ^2),cubic_two hχ]
    field_simp

theorem jacobi_ratio [IsAlgClosed K] (h3 : p ≠ 3) (hne : q ≠ p) (hχ : χ^3 = 1)
    (hnt : χ ≠ 1) :
    (jacobiSum χ χ / jacobiSum (χ^2) (χ^2)) ^ (size p/3) = (χ (p:ZMod q))^p := by
  have hn : (q:K) ≠ 0 := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp
    ((CharP.cast_eq_zero_iff K p q).mp h)).symm
  have hu : IsUnit (p:ZMod q) := isUnit_iff_ne_zero.mpr (fun h ↦ hne
    ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)))
  have : NeZero (q:K) := ⟨hn⟩
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K q
  have hψ := AddChar.zmodChar_primitive_of_primitive_root q hξ
  have hq0 : (Fintype.card (ZMod q):K) ≠ 0 := by rwa [ZMod.card]
  have hχ2 : χ^2 ≠ 1 := by rw [cubic_square hχ]; exact inv_ne_one.mpr hnt
  have h1 : χ*χ ≠ 1 := by rwa [← pow_two]
  have h2 : χ^2*χ^2 ≠ 1 := by rwa [cubic_two hχ]
  rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hq0 h1 hψ,
      jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hq0 h2 hψ, cubic_two hχ,← pow_two χ]
  have hg := gaussSum_ne_zero_of_nontrivial hq0 hnt hψ
  have hh := gaussSum_ne_zero_of_nontrivial hq0 hχ2 hψ
  rw [show ∀ x y : K, x*x/y/(y*y/x)=(x/y)^3 from
    fun x y ↦ by simp only [div_eq_mul_inv,mul_inv,inv_inv]; ring,
    ← pow_mul,Nat.mul_div_cancel' (size_dvd h3)]
  exact gauss_ratio h3 hu hχ _ hg hh

end Level23.Eisenstein
