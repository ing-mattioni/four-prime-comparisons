module
public import Level23.ComplexPlace
public import Level23.CubicInduction

/-! For every archimedean embedding, choose coordinates on the actual
Artin representation in which conjugation exchanges the two basis vectors. -/
@[expose] public section
open scoped ComplexConjugate
namespace Level23.Artin
open CubicInduction
noncomputable section

def exchange : V →ₗ[ℂ] V := rho t

theorem exchange_apply (x : V) : exchange x = ![x 1,x 0] := by
  change complexStd perm t x = _
  rw [complexStd_apply,perm_t,show std flip = !![(0 : ℤ), 1; 1, 0] by decide +kernel]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem conjugate_flip : ∀ s : S,
    (Finset.univ.filter (fun i ↦ s i = i)).card = 1 → ∃ d : S, s*d = d*CubicInduction.flip := by
  decide +kernel

theorem exchange_basis (ι : K →ₐ[ℚ] ℂ) {c : G} (hc : ∀ x, ι (c x) = conj (ι x)) :
    ∃ U : V ≃ₗ[ℂ] V, ∀ x, rho c (U x) = U (exchange x) := by
  obtain ⟨p,hp⟩ := conjugate_flip _ (conjugation_fixed ι hc)
  obtain ⟨a,ha⟩ := perm_bij.2 p
  have he : c*a = a*t := perm_bij.1 (by rw [map_mul,map_mul,perm_t,ha,hp])
  let U : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap (rho a) (rho a⁻¹)
    (by apply LinearMap.ext; intro x; change rho a (rho a⁻¹ x) = x; rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl)
    (by apply LinearMap.ext; intro x; change rho a⁻¹ (rho a x) = x; rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl)
  refine ⟨U,fun x => ?_⟩
  change rho c (rho a x) = rho a (rho t x)
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,he]

theorem absolute_exchange_basis (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    {c : Absolute} (hc : ∀ x, ι (c x) = conj (ι x)) :
    ∃ U : V ≃ₗ[ℂ] V, ∀ x, absoluteRho c (U x) = U (exchange x) := by
  refine exchange_basis (ι.comp embedding) (c := restriction c) ?_
  let : Algebra K (AlgebraicClosure ℚ) := embedding.toAlgebra
  intro x
  exact (congrArg ι (AlgEquiv.restrictNormal_commutes c K x)).trans (hc _)

end
end Level23.Artin
