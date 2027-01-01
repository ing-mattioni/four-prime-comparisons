module
public import Level23.PlaceCenter

/-! The distinguished local uniformizer and its central character. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

def uniformizer (v : Place) : (localRing v)ˣ := Units.mk0 (prime v : localRing v)
  (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero)

theorem uniformizer_val (v : Place) : (uniformizer v).val = (prime v : localRing v) := rfl

theorem toPadic_localPrime (v : Place) : toPadic v (localPrime v) = uniformizer v :=
  Units.ext (map_natCast (pad v) (prime v))

theorem Automorphic.Form.prime_center (B : Automorphic.Form) (v : Place) (x : B.H) :
    B.π (embedP v (scalar2 (uniformizer v))) x =
      (if v = place23 then 1 else Classical.character (prime v)) • x := by
  rw [← toPadic_localPrime,B.centerP,omegaP,omega_prime]

end
end Level23.Adelic
