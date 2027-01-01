module
public import Level23.UniPSEigen
public import Level23.UniCellData

/-! The normalized newvector yields the prescribed bi-level Hecke coefficient. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section

variable {v : Place} [Spec v]
namespace Param
variable (P : Param v)

theorem spherical : SphericalData v P.coeff :=
  SphericalData.of_inverse P.coeff_left P.coeff_right P.coeff_center P.coeff_inv P.coeff_hecke

end Param
end
end Level23.Adelic.Uniform
