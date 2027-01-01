module
public import Level23.DescentScalar
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! Why the change of basis is essential even on two copies of the
trivial representation. The line of slope t has no nonzero vector
over the base field if t lies outside that field. -/
@[expose] public section
open Matrix
namespace Level23.LineB.Descent

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def slope (t : K) : Matrix (Fin 2) (Fin 2) K := !![1, 0; t, 0]

theorem slope_idem (t : K) : IsIdempotentElem (slope t) := by
  change slope t * slope t = slope t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slope,Matrix.mul_apply,Fin.sum_univ_two]

theorem slope_not_defined (t : K) (ht : t ∉ Set.range (algebraMap k K)) :
    ¬ ∃ q : Matrix (Fin 2) (Fin 2) k, (algebraMap k K).mapMatrix q = slope t := by
  rintro ⟨q,hq⟩
  apply ht
  exact ⟨q 1 0,congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) hq⟩

theorem no_base_vector (t : K) (ht : t ∉ Set.range (algebraMap k K))
    (v : Fin 2 → k) (hv : slope t *ᵥ (algebraMap k K ∘ v) = algebraMap k K ∘ v) :
    v = 0 := by
  have he := congrFun hv 1
  simp [slope,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at he
  have h : v 0 = 0 := by
    by_contra hn
    apply ht
    refine ⟨v 1 / v 0,?_⟩
    rw [map_div₀,div_eq_iff ((map_ne_zero (algebraMap k K)).mpr hn)]
    exact he.symm
  have h' : v 1 = 0 := by simpa [h] using he.symm
  funext i
  fin_cases i <;> assumption

theorem slope_conjugacy (t : K) :
    ∃ u : Matrix (Fin 2) (Fin 2) K, IsUnit u ∧ u * slope t = slope 0 * u := by
  refine ⟨!![1,0;-t,1],?_,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slope,Matrix.mul_apply,Fin.sum_univ_two]

end Level23.LineB.Descent
