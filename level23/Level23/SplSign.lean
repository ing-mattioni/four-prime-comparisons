module
public import Level23.SplSignLocal
public import Level23.SplSignScalar

/-! Artin data of the sign character of the cubic splitting field.
The finite factors use all arithmetic Frobenius lifts and the actual
inertia invariants. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical ComplexConjugate
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Geom

variable (m : Parameter)

theorem arithmetic_sign : ArithmeticData (signRep m) (signFactors m) (level m) 0 1 := by
  refine ⟨?_,sign_conductor m,?_,sign_completion m⟩
  · intro p Q hq hp g hg
    let _ : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨a,he,hs⟩ := normalized_discr m
    obtain ⟨h,hh⟩ := sign_restrict m g (Q.inertia _)
    refine ⟨h,?_⟩
    rw [hh]
    change _ = 1 - C (nebentypus (disc m) p.val) * X
    by_cases hd : p.val ∣ (disc m).natAbs
    · have hram := (ramified_iff_factor m he hs p.val Q).mpr hd
      rw [sign_ramified m Q hram,nebentypus_prime m he p.val,(det_zero m (disc m) p.val).mpr hd]
      simp [reverse,reflect_one]
    have hu := not_ne_iff.mp (mt (ramified_iff_factor m he hs p.val Q).mp hd)
    rw [sign_unramified m Q hu,finrank_top,Module.finrank_self,pow_one,
      sign_frobenius m p.val hd Q hg,scalar_reverse]
  · intro ι
    simpa only [pow_zero,pow_one,one_mul] using sign_parity m ι

end
end Level23.Artin.CubicFamily.Split
