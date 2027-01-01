module
public import Level23.PlaceSpherical

/-! Reduction to nonnegative radial values, including the central factor under inversion. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable {v : Place}

private theorem inverse_diagP (r : (v.adicCompletion ℚ)ˣ) (n : ℕ) :
    (scalar2 (toPadic v r) * scale (uniformizer v ^ n) 1)⁻¹ =
      scalar2 (toPadic v r⁻¹) * scale (uniformizer v ^ (-(n:ℤ))) 1 := by
  have he : (scale (uniformizer v ^ n) 1)⁻¹ = scale (uniformizer v ^ n)⁻¹ 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scale]
  rw [mul_inv_rev,he,zpow_neg,zpow_natCast,map_inv,map_inv,← map_inv,scalar2,
    Matrix.GeneralLinearGroup.scalar_commute]

theorem normalP (g : G (localRing v)) :
    ∃ (r : (v.adicCompletion ℚ)ˣ) (n : ℕ) (k l : levelP v) (rev w : Bool),
      (rev = true ∨ w = true → v = place23) ∧
      g = k.val *
        (if rev then (scalar2 (toPadic v r) * scale (uniformizer v ^ n) 1)⁻¹
        else scalar2 (toPadic v r) * scale (uniformizer v ^ n) 1) * switchP v w * l.val := by
  by_cases hv : v = place23
  · obtain ⟨u,n,k,l,w,he⟩ := iwahoriP g
    cases n with
    | ofNat m =>
      refine ⟨fromPadic v u,m,k,l,false,w,fun _ => hv,?_⟩
      simp only [Bool.false_eq_true,ite_false,toPadic_fromPadic]
      rw [he,Int.ofNat_eq_natCast,zpow_natCast,scalar2,
        Matrix.GeneralLinearGroup.scalar_commute u k.val,mul_assoc k.val]
    | negSucc m =>
      refine ⟨(fromPadic v u)⁻¹,m+1,k,l,true,w,fun _ => hv,?_⟩
      simp only [ite_true,inverse_diagP,inv_inv,toPadic_fromPadic]
      rw [he,show Int.negSucc m = -((m+1 : ℕ) : ℤ) by omega,scalar2,
        Matrix.GeneralLinearGroup.scalar_commute u k.val,mul_assoc k.val]
  · obtain ⟨u,n,k,l,he⟩ := cartan hv g
    refine ⟨fromPadic v u,n,k,l,false,false,by simp,?_⟩
    simp only [switchP,Bool.false_eq_true,ite_false,toPadic_fromPadic,mul_one]
    rw [he,scalar2,Matrix.GeneralLinearGroup.scalar_commute u k.val,mul_assoc k.val]

namespace Automorphic.Form
variable (B : Form)

theorem coeff_inverse (g : G (localRing v)) :
    B.localCoeff v g⁻¹ = conj (B.localCoeff v g) := by
  rw [localCoeff,localCoeff,unitCoeff,unitCoeff,map_inv,map_div₀,inner_conj_symm,inner_conj_symm,
    ← (B.π (embedP v g)).inner_map_map B.vector (B.π (embedP v g)⁻¹ B.vector),
    ← B.mul_act,mul_inv_cancel,map_one]
  rfl

theorem coeff_normal (r : (v.adicCompletion ℚ)ˣ) (n : ℕ) (k l : levelP v) (rev w : Bool)
    (hv : rev = true ∨ w = true → v = place23) :
    B.localCoeff v (k.val *
        (if rev then (scalar2 (toPadic v r) * scale (uniformizer v ^ n) 1)⁻¹
        else scalar2 (toPadic v r) * scale (uniformizer v ^ n) 1) * switchP v w * l.val) =
      if w then 0
      else if rev then conj (omegaP v r * B.localCoeff v (scale (uniformizer v ^ n) 1))
      else omegaP v r * B.localCoeff v (scale (uniformizer v ^ n) 1) := by
  rw [B.coeff_right _ _ _ l.property,mul_assoc,B.coeff_left _ _ _ k.property]
  cases w
  · cases rev <;> simp only [switchP,Bool.false_eq_true,ite_false,ite_true,mul_one,
      B.coeff_inverse,B.coeff_center]
  · obtain rfl := hv (Or.inr rfl)
    cases rev <;> simp only [switchP, Bool.false_eq_true, ite_false, ite_true, inverse_diagP,
      mul_assoc,B.coeff_center,B.coeff_weyl23,mul_zero]

end Automorphic.Form
end
end Level23.Adelic
