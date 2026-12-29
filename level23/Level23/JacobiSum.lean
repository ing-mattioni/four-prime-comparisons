module
public import Level23.Gauss

/-! Integral coordinates for the cubic Jacobi sum and their reduction
to every coefficient field containing a primitive cube root of unity. -/
@[expose] public section
noncomputable section
namespace Level23.Eisenstein.Integral
open Polynomial
abbrev E := AdjoinRoot (cyclotomic 3 ℤ)
def z : E := AdjoinRoot.root (cyclotomic 3 ℤ)
instance domain : IsDomain E :=
  AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible (by decide : 0 < 3)).prime

theorem rel : z^2+z+1=0 := by
  have h := AdjoinRoot.eval₂_root (cyclotomic 3 ℤ)
  conv at h => lhs; rhs; rw [cyclotomic_three]
  simpa [z] using h

variable {K : Type*} [Field K] {w : K}

def reduce (hw : IsPrimitiveRoot w 3) : E →+* K :=
  AdjoinRoot.lift (Int.castRingHom K) w (by
    rw [cyclotomic_three]
    simpa using Local.root_eq hw)

theorem reduce_z (hw : IsPrimitiveRoot w 3) : reduce hw z = w :=
  AdjoinRoot.lift_root _

theorem primitive : IsPrimitiveRoot z 3 := by
  refine IsPrimitiveRoot.mk_of_lt z (by decide) ?_ ?_
  · linear_combination (z-1)*rel
  · intro l hl hu h
    obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 3
    have he := congrArg (reduce hw) h
    rw [map_pow,reduce_z,map_one] at he
    exact hw.pow_ne_one_of_pos_of_lt hl.ne' hu he

theorem coords {x : E} (hx : x ∈ Algebra.adjoin ℤ ({z} : Set E)) :
    ∃ a b : ℤ, x = a+z*b := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = z := Set.mem_singleton_iff.mp hx
    exact ⟨0,1,by simp⟩
  | algebraMap r => exact ⟨r,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    refine ⟨a*c-b*d,a*d+b*c-b*d,?_⟩
    push_cast
    linear_combination (b:E)*d*rel

variable {q : ℕ} [hq : Fact q.Prime] {χ : MulChar (ZMod q) E}

theorem primary (hχ : χ^3=1) (hd : 3 ∣ q-1) :
    ∃ a b : ℤ, jacobiSum χ χ = a+z*b ∧ (3:ℤ) ∣ b ∧ ¬ (3:ℤ) ∣ a := by
  obtain ⟨x,hx,he⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3) hχ hχ
    (by rwa [ZMod.card]) primitive
  obtain ⟨a,b,rfl⟩ := coords hx
  refine ⟨3*b-1,3*(b-a),?_,by omega,by omega⟩
  rw [he]
  push_cast
  linear_combination ((a:E)+z*b-3*b)*rel

omit hq in
theorem mapped_cube (hw : IsPrimitiveRoot w 3) (hχ : χ^3 = 1) :
    (χ.ringHomComp (reduce hw))^3 = 1 := by
  apply MulChar.ext
  intro x
  rw [MulChar.pow_apply' _ (by decide : (3:ℕ) ≠ 0),MulChar.ringHomComp_apply,
      ← map_pow,← MulChar.pow_apply' _ (by decide : (3:ℕ) ≠ 0),hχ,
      MulChar.one_apply_coe,map_one,MulChar.one_apply_coe]

theorem mapped_nontrivial (hw : IsPrimitiveRoot w 3) (hχ : χ^3 = 1) (hnt : χ ≠ 1) :
    χ.ringHomComp (reduce hw) ≠ 1 := by
  intro h
  apply hnt
  apply MulChar.ext
  intro x
  obtain ⟨k,hk,he⟩ := MulChar.exists_apply_eq_pow hχ primitive x.ne_zero
  have ht := congrArg (fun c : MulChar (ZMod q) K ↦ c x) h
  change (χ.ringHomComp (reduce hw)) x = (1:MulChar (ZMod q) K) x at ht
  rw [MulChar.ringHomComp_apply,he,map_pow,reduce_z,MulChar.one_apply_coe] at ht
  have hd := (hw.pow_eq_one_iff_dvd k).mp ht
  rw [he,MulChar.one_apply_coe,(primitive.pow_eq_one_iff_dvd k).mpr hd]

theorem conjugate (hw : IsPrimitiveRoot w 3) (hχ : χ^3 = 1) :
    (χ.ringHomComp (reduce hw))^2 = χ.ringHomComp (reduce (hw.pow_of_coprime 2 (by decide))) := by
  apply MulChar.ext
  intro x
  obtain ⟨k,hk,he⟩ := MulChar.exists_apply_eq_pow hχ primitive x.ne_zero
  rw [MulChar.pow_apply' _ (by decide : (2:ℕ) ≠ 0),MulChar.ringHomComp_apply,
      MulChar.ringHomComp_apply,he,map_pow,map_pow,reduce_z,reduce_z,
      ← pow_mul,← pow_mul,mul_comm]

theorem norm_sum (hχ : χ^3=1) (hnt : χ ≠ 1) {a b : ℤ}
    (he : jacobiSum χ χ = a+z*b) : norm a b = q := by
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 3
  have ht := mapped_nontrivial hw hχ hnt
  have hu := cubic_square (mapped_cube hw hχ)
  have hh : χ.ringHomComp (reduce hw) * χ.ringHomComp (reduce hw) ≠ 1 := by
    rw [← pow_two,hu]; exact inv_ne_one.mpr ht
  have hr : ringChar ℂ ≠ ringChar (ZMod q) := by
    rw [ringChar.eq ℂ 0,ringChar.eq (ZMod q) q]
    exact hq.out.ne_zero.symm
  have hs := jacobiSum_mul_jacobiSum_inv hr ht ht hh
  rw [← hu,conjugate hw hχ,jacobiSum_ringHomComp,jacobiSum_ringHomComp,
    he,map_add,map_add,map_mul,map_mul,reduce_z,reduce_z,ZMod.card] at hs
  simp only [map_intCast] at hs
  suffices hh : ((norm a b:ℤ):ℂ) = (q:ℂ) by exact_mod_cast hh
  unfold norm; push_cast
  linear_combination hs - (a:ℂ)*b*Local.root_eq hw - (b:ℂ)^2*hw.pow_eq_one

end Level23.Eisenstein.Integral
