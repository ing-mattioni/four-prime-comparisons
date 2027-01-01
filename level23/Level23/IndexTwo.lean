module
public import Level23.MonomialSimple
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring

/-! Quadratic induction. No choice of a splitting of the extension is needed.
In particular the inert formula retains the factor χ(g²). -/
@[expose] public section
open Representation
namespace Level23.Monomial.IndexTwo
noncomputable section
variable {G k : Type*} [Group G] [Field k] {H : Subgroup G}
  (hH : H.index = 2) {t : G} (ht : t ∉ H) (χ : H →* k)

include hH ht in
theorem cosets (g : G) : ∃! i : Fin 2, ∃ h : H, g = ![1,t] i * h.val := by
  have he (h : H) : t * h.val ∉ H := fun hp =>
    ht ((Subgroup.mul_mem_iff_of_index_two hH).mp hp |>.mpr h.property)
  by_cases hg : g ∈ H
  · refine ⟨0, ⟨⟨g,hg⟩, (one_mul g).symm⟩, ?_⟩
    rintro i ⟨h, rfl⟩
    fin_cases i
    · rfl
    · exact (he h hg).elim
  · have hh : t⁻¹ * g ∈ H := (Subgroup.mul_mem_iff_of_index_two hH).mpr
      (by simp [ht, hg])
    refine ⟨1, ⟨⟨_,hh⟩, (mul_inv_cancel_left _ _).symm⟩, ?_⟩
    rintro i ⟨h,rfl⟩
    fin_cases i
    · exact (hg (by simp)).elim
    · rfl

def chart : Chart H (Fin 2) := ⟨![1,t], cosets hH ht⟩

def conjugate (hH : H.index = 2) (t : G) (a : H) : H :=
  ⟨t⁻¹ * a.val * t, by simp only [Subgroup.mul_mem_iff_of_index_two hH,
    Subgroup.inv_mem_iff, a.property, iff_true, iff_self]⟩

theorem on_subgroup (a : H) (i : Fin 2) :
    a.val * (chart hH ht).r i =
      (chart hH ht).r i * (![a, conjugate hH t a] i).val := by
  fin_cases i <;> simp [chart, conjugate, ← mul_assoc]

theorem irreducible (ha : ∃ a : H, χ a ≠ χ (conjugate hH t a)) :
    ((chart hH ht).model χ).IsIrreducible := by
  obtain ⟨a,ha⟩ := ha
  apply Chart.irreducible
  intro i j hij
  refine ⟨a.val, ![a, conjugate hH t a], on_subgroup hH ht a, ?_⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact ha
  · exact Ne.symm ha
  · exact (hij rfl).elim

theorem matrix_split (a : H) :
    LinearMap.toMatrix (Pi.basisFun k (Fin 2)) (Pi.basisFun k (Fin 2))
      ((chart hH ht).model χ a.val) = !![χ a, 0; 0, χ (conjugate hH t a)] := by
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Chart.diagonal _ χ _ _ (on_subgroup hH ht a)]
  fin_cases i <;> fin_cases j <;> simp

theorem split_factor (a : H) (x : k) :
    LinearMap.det (1 - x • (chart hH ht).model χ a.val) =
      (1 - χ a * x) * (1 - χ (conjugate hH t a) * x) := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun k (Fin 2)), map_sub, LinearMap.toMatrix_one,
    map_smul, matrix_split, Matrix.det_fin_two]
  simp [mul_comm]

theorem matrix_inert {g : G} (hg : g ∉ H) :
    ∃ a b : H, (a * b).val = g ^ 2 ∧
      LinearMap.toMatrix (Pi.basisFun k (Fin 2)) (Pi.basisFun k (Fin 2))
        ((chart hH ht).model χ g) = !![0, χ a; χ b, 0] := by
  let a : H := ⟨g * t, (Subgroup.mul_mem_iff_of_index_two hH).mpr (by simp [hg, ht])⟩
  let b : H := ⟨t⁻¹ * g, (Subgroup.mul_mem_iff_of_index_two hH).mpr (by simp [hg, ht])⟩
  refine ⟨a, b, by simp [a, b, mul_assoc, pow_two], ?_⟩
  have he (i : Fin 2) : g * (chart hH ht).r i =
      (chart hH ht).r (1 - i) * (![b,a] i).val := by
    fin_cases i <;> simp [chart, a, b]
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
  change ((chart hH ht).action χ g (Pi.basisFun k (Fin 2) j)) i = _
  rw [Chart.action_basis, he, Chart.col_mul]
  fin_cases i <;> fin_cases j <;> simp

theorem inert_det {g : G} (hg : g ∉ H) :
    LinearMap.det ((chart hH ht).model χ g) =
      -χ ⟨g ^ 2, Subgroup.sq_mem_of_index_two hH g⟩ := by
  obtain ⟨a,b,he,hm⟩ := matrix_inert hH ht χ hg
  rw [← LinearMap.det_toMatrix (Pi.basisFun k (Fin 2)), hm, Matrix.det_fin_two,
    show (⟨g ^ 2, Subgroup.sq_mem_of_index_two hH g⟩ : H) = a * b from Subtype.ext he.symm, map_mul]
  simp

theorem inert_factor {g : G} (hg : g ∉ H) (x : k) :
    LinearMap.det (1 - x • (chart hH ht).model χ g) =
      1 - χ ⟨g ^ 2, Subgroup.sq_mem_of_index_two hH g⟩ * x ^ 2 := by
  obtain ⟨a,b,he,hm⟩ := matrix_inert hH ht χ hg
  rw [← LinearMap.det_toMatrix (Pi.basisFun k (Fin 2)), map_sub, LinearMap.toMatrix_one,
    map_smul, hm, Matrix.det_fin_two,
    show (⟨g ^ 2, Subgroup.sq_mem_of_index_two hH g⟩ : H) = a * b from Subtype.ext he.symm, map_mul]
  simp
  ring

theorem odd {c : G} (hc : c ∉ H) (hc2 : c ^ 2 = 1) :
    LinearMap.det ((chart hH ht).model χ c) = -1 := by
  rw [inert_det hH ht χ hc,
    show (⟨c ^ 2, Subgroup.sq_mem_of_index_two hH c⟩ : H) = 1 from Subtype.ext hc2, map_one]

end
end Level23.Monomial.IndexTwo
