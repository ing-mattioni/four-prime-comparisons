module
public import Level23.UniPSTwistSmooth
public import Level23.UniPSSpherical
public import Level23.UniCellCoeff
public import Level23.UnitaryUniqueness

/-! Equivalence of the two orderings on smooth normalized principal series.
At ramified places conjugation by the Fricke element reverses the diagonal
and the determinant twist cancels the central factor. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Principal (Mat affine_diagN)

variable {v : Place} [Spec v]
namespace Param
variable (P : Param v)

theorem reversed_explicit (hv : bad v) (g : Mat v) : P.reversedCoeff g = P.coeff g := by
  refine P.spherical.eq_of_diagonal_bad hv P.coeff_inv (P.rev_left hv) (P.rev_right hv)
    P.rev_center P.rev_inverse (fun n => ?_) g
  have hd : (Orbit.diagN v n).det = uniformizer v ^ n := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,Orbit.diagN]
    simp [scale]
  rw [P.fricke_coeff,affine_diagN,hd,P.coeff_center,← mul_assoc,centre_mul_self,one_mul,P.coeff_inv]
  exact P.spherical.real_bad hv P.coeff_one n

theorem interchange : P.Interchange := by
  by_cases hv : bad v
  · obtain ⟨U,hU,_⟩ := Level23.Gram.cyclic_equivalence P.twist P.π P.fricke P.unit
      P.twist_total P.total (P.reversed_explicit hv)
    exact P.interchange_twist hv U hU.2
  · let Q := P.swap hv
    have h : ∀ g, Q.coeff g = P.coeff g :=
      Q.spherical.unique P.spherical (Q.coeff_one.trans P.coeff_one.symm)
    obtain ⟨U,hU,_⟩ := Level23.Gram.cyclic_equivalence Q.π P.π Q.unit P.unit Q.total P.total h
    exact P.interchange_of_unitary Q.π Q.embed Q.injective Q.inner_embed Q.π_embed
      Q.smooth_vectors U hU.2

end Param
end
end Level23.Adelic.Uniform
