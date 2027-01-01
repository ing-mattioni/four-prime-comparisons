module
public import Level23.HardyParameter
public import Level23.HardyPair
public import Level23.Monomial

/-! The real Weil parameter in the weight-one case is the induction of
the trivial character of ℂˣ. It is also the restriction at infinity of
the absolute Artin representation. On the two extremal vectors of the
Szegő space the component involution acts by the same permutation. -/
@[expose] public section
open scoped ComplexConjugate
namespace Level23
noncomputable section

namespace WReal
open Representation Monomial

theorem cosets (x : WReal) : ∃ i : Fin 2, ∃ h : embed.range, x = ![1,j] i * h.val := by
  obtain ⟨z,h|h⟩ := decomposition x
  · exact ⟨0,⟨embed z,⟨z,rfl⟩⟩,h.trans (one_mul _).symm⟩
  · refine ⟨1,⟨embed (conjugate z),⟨conjugate z,rfl⟩⟩,?_⟩
    change x = j * embed (conjugate z)
    rw [j_complex,conjugate_twice,h]

def inducedParameter :
    (ind embed.range.subtype (line (1 : embed.range →* ℂ))).Equiv parameter := by
  refine orbitEquiv (1 : embed.range →* ℂ) parameter ![1,0] ?_ ![1,j] cosets
    (Pi.basisFun ℂ (Fin 2)) ?_
  · rintro ⟨_,z,rfl⟩
    change parameter (embed z) ![1,0] = (1 : ℂ) • ![1,0]
    rw [parameter_connected,one_smul]
    rfl
  · intro i
    rw [Pi.basisFun_apply]
    fin_cases i
    · change Pi.single (0 : Fin 2) (1 : ℂ) = parameter 1 ![1,0]
      rw [map_one]
      funext k
      fin_cases k <;> simp
    · change Pi.single (1 : Fin 2) (1 : ℂ) = parameter j ![1,0]
      rw [parameter_j,Artin.exchange_apply]
      funext k
      fin_cases k <;> simp

theorem induced_absolute (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    {c : Artin.Absolute} (hc : ∀ x, ι (c x) = conj (ι x)) :
    Nonempty ((ind embed.range.subtype (line (1 : embed.range →* ℂ))).Equiv
      (Artin.absoluteRho.comp (lift c (square_conjugation ι hc)))) := by
  obtain ⟨U,hU⟩ := artin_parameter ι hc
  refine ⟨inducedParameter.trans (.mk U ?_)⟩
  intro w
  apply LinearMap.ext
  intro x
  exact (hU w x).symm

end WReal

namespace Adelic.Automorphic
open UpperHalfPlane Form WReal

/-- The order-two component map, sending j to the real reflection J. -/
def componentMap : WReal →* G ℝ := WReal.lift J (by rw [← sq,J_sq])

theorem componentMap_continuous : Continuous componentMap := WReal.lift_continuous _ _

theorem extremal_parameter (w : WReal) (x : Artin.V) :
    infinityAction (componentMap w) (extremal x) = extremal (WReal.parameter w x) := by
  rw [componentMap,WReal.parameter,WReal.lift_apply,WReal.lift_apply]
  cases WReal.component w
  · simp
  · exact extremal_swap x

theorem real_parameter_matching (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    {c : Artin.Absolute} (hc : ∀ x, ι (c x) = conj (ι x)) :
    ∃ U : Artin.V ≃ₗ[ℂ] Artin.V, ∀ w x,
      Artin.absoluteRho (WReal.lift c (square_conjugation ι hc) w) (U x) = U (parameter w x) ∧
      infinityAction (componentMap w) (extremal x) = extremal (parameter w x) ∧
      parameter w (parityBasis x) = parityBasis (fun i => (WReal.sign w)^exponent i * x i) := by
  obtain ⟨U,hU⟩ := artin_parameter ι hc
  exact ⟨U,fun w x => ⟨hU w x,extremal_parameter w x,parity_action w x⟩⟩

end Adelic.Automorphic
end
end Level23
