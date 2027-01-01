module
public import Level23.GeoArtin

/-! The sign constituent of the regular Galois representation is the
determinant of the plane. Its factors include the odd real parity. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical ComplexConjugate
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Reciprocity

variable (m : Parameter)

def signRep : Representation ℂ Gal(L m/ℚ) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp (LinearMap.det.comp (rep m))

theorem sign_det (g : Gal(L m/ℚ)) (x : ℂ) :
    signRep m g x = LinearMap.det (rep m g) * x := rfl

theorem sign_apply (g : Gal(L m/ℚ)) (x : ℂ) :
    signRep m g x = (((Equiv.Perm.sign (action m g) : ℤˣ) : ℤ) : ℂ) * x := by
  rw [sign_det,determinant_sign]

def signFactors : Factors where
  poly p := 1 - C (nebentypus (disc m) p.val) * X
  scale s := (↑(Real.sqrt (level m)) : ℂ) ^ s * Complex.Gammaℝ (s+1)

theorem sign_completion : (signFactors m).scale = scaleOf (level m) 0 1 := by
  funext s
  simp [signFactors,scaleOf,Geom.normalize_level]

end
end Level23.Artin.CubicFamily.Split
