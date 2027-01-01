module
public import Level23.FamLocalGauss
public import Level23.FamLocalNorm

/-!
The binary form is scaled by the norm u² + (4AC−B²)v². This gives
the level-one multiplier on the congruence subgroup a ≡ 1 mod N,
without restricting the valuation of primes dividing the modulus.
-/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section
namespace Binary
variable {R : Type*} [CommRing R]

def form (A B C : R) (z : R × R) := A*z.1^2+B*z.1*z.2+C*z.2^2

def scale (A B C u v : R) (z : R × R) : R × R :=
  ((u+B*v)*z.1+2*C*v*z.2,(-2*A*v)*z.1+(u-B*v)*z.2)

theorem form_scale (A B C u v : R) (z : R × R) :
    form A B C (scale A B C u v z) = (u^2+(4*A*C-B^2)*v^2)*form A B C z := by
  simp only [form,scale]
  ring

theorem scale_twice (A B C u v : R) (z : R × R) :
    scale A B C u (-v) (scale A B C u v z) =
    ((u^2+(4*A*C-B^2)*v^2)*z.1,(u^2+(4*A*C-B^2)*v^2)*z.2) := by
  apply Prod.ext <;> simp only [scale] <;> ring

theorem scale_inj (A B C u v : R) (h : IsUnit (u^2+(4*A*C-B^2)*v^2)) :
    Function.Injective (scale A B C u v) := by
  intro x y he
  have hh := congrArg (scale A B C u (-v)) he
  rw [scale_twice,scale_twice] at hh
  exact Prod.ext (h.mul_left_cancel (congrArg Prod.fst hh)) (h.mul_left_cancel (congrArg Prod.snd hh))

def sum [Fintype R] (A B C a : R) (ψ : R → ℂ) : ℂ :=
  ∑ z : R × R, ψ (a * form A B C z)

theorem sum_norm [Fintype R] (A B C a : R) (ψ : R → ℂ) (ha : IsUnit a)
    (h : ∃ u v : R, u^2+(4*A*C-B^2)*v^2 = a) :
    sum A B C a ψ = sum A B C 1 ψ := by
  obtain ⟨u,v,hv⟩ := h
  have hinj := scale_inj A B C u v (hv.symm ▸ ha)
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  apply Fintype.sum_equiv e
  intro z
  change ψ _ = ψ (1 * form A B C (scale A B C u v z))
  rw [one_mul,form_scale,hv]

theorem sum_mod (A B C a : ℤ) (c N : ℕ) [NeZero c] (ψ : ZMod c → ℂ)
    (hN : 4*A*C-B^2 = (N : ℤ)) (ho : Odd c) (ha : IsCoprime a (c : ℤ))
    (h : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ N → IsSquare (a : ZMod p)) :
    sum (A : ZMod c) B C a ψ = sum (A : ZMod c) B C 1 ψ := by
  have hu : IsUnit (a : ZMod c) := (ZMod.coe_int_isUnit_iff_isCoprime a c).mpr ha.symm
  apply sum_norm _ _ _ _ _ hu
  have he : (4 : ZMod c)*A*C-B^2 = ((N : ℤ) : ZMod c) := by rw [← hN]; push_cast; rfl
  rw [he]
  apply norm_mod c ho _ _ hu
  intro p hp hd hz
  rw [Int.cast_natCast,ZMod.natCast_eq_zero_iff] at hz
  exact h p hp hd hz

theorem gaussBinary_eq (A B C a : ℤ) (c : ℕ) [NeZero c] :
    gaussBinary A B C a c =
      sum (A : ZMod c) B C a ZMod.stdAddChar := by
  rw [sum,Fintype.sum_prod_type]
  rfl

end Binary

theorem gaussBinary_one (A B C a : ℤ) (c N : ℕ) [NeZero c] (hN : 4*A*C-B^2 = (N : ℤ))
    (ho : Odd c) (ha : IsCoprime a (c : ℤ)) (h : a ≡ 1 [ZMOD N]) :
    gaussBinary A B C a c = gaussBinary A B C 1 c := by
  rw [Binary.gaussBinary_eq,Binary.gaussBinary_eq,Int.cast_one]
  apply Binary.sum_mod A B C a c N ZMod.stdAddChar hN ho ha
  intro p _ _ hd
  rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr (h.of_dvd (Int.natCast_dvd_natCast.mpr hd)),Int.cast_one]
  exact IsSquare.one

end
end Level23.Artin.CubicFamily
