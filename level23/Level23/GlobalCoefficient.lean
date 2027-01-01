module
public import Level23.LocalCoefficient
public import Level23.LocalPolynomial
public import Level23.LocalNewvector
public import Level23.HardyCoefficient
public import Level23.UnitaryComponents
public import Level23.PlaceParameter

/-! Reconstruction of the cyclic adelic matrix coefficient. Every input to
the answer is a local coordinate, a root count, the central character or
the real weight-one kernel. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Adelic.Automorphic
open Orbit Tensor
noncomputable section

def globalAnswer (g : G A) : ℂ :=
  infinityCoeff (arch g) * ∏' v, finiteAnswer v (atP v (finitePart g))

theorem global_explicit (g : G A) : petersson.unitCoeff g = globalAnswer g := by
  rw [global_explicit_infinity,globalAnswer]
  simp_rw [coefficient_finite]

theorem finite_explicit (g : G F) (s : Finset Place)
    (hs : ∀ v, v ∉ s → atP v g ∈ levelP v) :
    petersson.unitCoeff (inc g) = ∏ v ∈ s, finiteAnswer v (atP v g) := by
  rw [petersson.finite_coeff unique_type g s hs]
  simp_rw [coefficient_finite]

theorem almost_one (g : G F) :
    {v | finiteAnswer v (atP v g) ≠ 1}.Finite := by
  refine (finite_regular g).subset ?_
  intro v hv h
  exact hv ((coefficient_finite v petersson _).symm.trans (petersson.local_one _ _ h))

theorem prime_coefficient (v : Place) (g : G (localRing v)) :
    inner ℂ (primeVector v 1) (primeAction v g (primeVector v 1)) = finiteAnswer v g := by
  rw [primeAction_vector,mul_one,prime_inner,inv_one,one_mul,coefficient_finite]

theorem global_orbit (g : G A) : petersson.π g (orbit 1) = orbit g := by
  rw [orbit,orbit,map_smul,← petersson.mul_act,mul_one]

theorem cyclic_coefficient (g : G A) :
    inner ℂ (orbit 1) (petersson.π g (orbit 1)) = globalAnswer g := by
  rw [global_orbit,orbit_inner,inv_one,one_mul,global_explicit]

end
end Level23.Adelic.Automorphic
