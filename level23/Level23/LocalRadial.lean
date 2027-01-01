module
public import Level23.LocalHaar
public import Level23.LocalInvariant
public import Level23.PlaceWeyl

/-! Spherical functions of the cyclic line and their local Hecke equation. -/
@[expose] public section
open NumberField OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped Classical
namespace Level23.Adelic.Orbit
open Automorphic
noncomputable section

variable (v : Place) (B : Automorphic.Form)
local instance (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

def diagN (n : ℕ) := scale (uniformizer v ^ n) 1
def radial (n : ℕ) : ℂ := B.localCoeff v (diagN v n)

theorem diagZero : diagN v 0 = 1 := by
  rw [diagN,pow_zero,← scalar2_scaleP,map_one]

theorem radial_zero : radial v B 0 = 1 := by
  rw [radial,diagZero,B.local_one _ _ (levelP v).one_mem]

theorem shift_equation (g : G (localRing v)) :
    ∑ i : Ixp v, B.localCoeff v (g * primeShift v i) =
      (Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ) * B.localCoeff v g := by
  simp only [Automorphic.Form.localCoeff,Automorphic.Form.unitCoeff,map_mul (embedP v),B.mul_act]
  rw [← Finset.sum_div,← inner_sum,← map_sum,local_hecke,map_smul,inner_smul_right,
    mul_div_assoc]

theorem prime_ne (hv : v ≠ place23) : prime v ≠ 23 := by
  intro h
  apply hv
  apply Rat.HeightOneSpectrum.primesEquiv.injective
  exact Subtype.ext (h.trans prime23.symm)

theorem split_sum (f : Ixp v → ℂ) (a b : ℂ)
    (hu : ∀ i, f ⟨some i,Or.inr rfl⟩ = a)
    (hd : ∀ h, f ⟨none,h⟩ = b) :
    ∑ i, f i = (prime v : ℂ) * a + (if v = place23 then 0 else b) := by
  by_cases hv : v = place23
  · let e : Fin (prime v) ≃ Ixp v := Equiv.ofBijective
      (fun i ↦ ⟨some i, Or.inr rfl⟩) (by
        constructor
        · intro i j he
          exact Option.some.inj (congrArg Subtype.val he)
        · rintro ⟨i, hi⟩
          cases i with
          | none => simp [heckeAllowed, hv,prime23] at hi
          | some i => exact ⟨i,rfl⟩)
    rw [← Equiv.sum_comp e f,ite_eq_left hv,add_zero]
    have he (i) : f (e i) = a := hu _
    simp [he]
  · let e : Option (Fin (prime v)) ≃ Ixp v :=
      { toFun := fun i ↦ ⟨i, Or.inl (prime_ne v hv)⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Equiv.sum_comp e f, Fintype.sum_option,ite_eq_right hv]
    have he (i) : f (e (some i)) = a := hu _
    have hf : f (e none) = b := hd _
    simp [he,hf,add_comm]

end
end Level23.Adelic.Orbit
