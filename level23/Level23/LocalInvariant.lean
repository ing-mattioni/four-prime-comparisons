module
public import Level23.UnitaryPrime
public import Level23.PlaceUniform

/-! Compact bi-invariance and the twisted central transformation. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical
namespace Level23.Adelic.Automorphic.Form
noncomputable section

variable (B : Form) (v : Place) (g k : G (localRing v))

theorem coeff_right (hk : k ∈ levelP v) :
    B.localCoeff v (g*k) = B.localCoeff v g := by
  rw [localCoeff,unitCoeff,map_mul,mul_act,B.fixedP _ _ hk]
  rfl

theorem coeff_left (hk : k ∈ levelP v) :
    B.localCoeff v (k*g) = B.localCoeff v g := by
  have hi := (B.π (embedP v k)).inner_map_map B.vector (B.π (embedP v g) B.vector)
  rw [B.fixedP _ _ hk] at hi
  rw [localCoeff,unitCoeff,map_mul,mul_act,hi]
  rfl

theorem coeff_center (r : (v.adicCompletion ℚ)ˣ) :
    B.localCoeff v (scalar2 (toPadic v r) * g) = omegaP v r * B.localCoeff v g := by
  rw [localCoeff,unitCoeff,map_mul,mul_act,B.centerP,inner_smul_right,mul_div_assoc]
  rfl

theorem coeff_prime :
    B.localCoeff v (scalar2 (uniformizer v) * g) =
      (if v = place23 then 1 else Classical.character (prime v)) * B.localCoeff v g := by
  rw [localCoeff,unitCoeff,map_mul,mul_act,B.prime_center,inner_smul_right,mul_div_assoc]
  rfl

end
end Level23.Adelic.Automorphic.Form
