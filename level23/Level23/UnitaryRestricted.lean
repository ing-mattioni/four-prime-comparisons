module
public import Level23.UnitaryGramTotal
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! A restricted tensor product with arbitrary local Hilbert vectors.
Schur positivity gives positivity on every finite family of tuples. -/
@[expose] public section
open Filter Matrix
open scoped Classical ComplexOrder ComplexConjugate
namespace Level23.Restricted
noncomputable section

variable {ι R : Type} {E : ι → Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  {u : ∀ i, E i}

abbrev Tuple (R : Type) (u : ∀ i, E i) := R × {x : ∀ i, E i // ∀ᶠ i in cofinite, x i = u i}

def k (x y : Tuple R u) : ℂ :=
  inner ℂ x.1 y.1 * ∏' i, inner ℂ (x.2.val i) (y.2.val i)

theorem psd_fin {α : Type} [Finite α] (x : α → Tuple R u) (s : Finset ι) :
    (Matrix.of fun a b => inner ℂ (x a).1 (x b).1 *
      ∏ i ∈ s, inner ℂ ((x a).2.val i) ((x b).2.val i)).PosSemidef := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,mul_one]
    exact posSemidef_gram ℂ (fun a => (x a).1)
  | @insert i s hi ih =>
    convert ih.hadamard (posSemidef_gram ℂ (fun a => (x a).2.val i)) using 1
    ext a b
    simp [Finset.prod_insert hi,mul_comm,mul_left_comm]

variable (hu : ∀ i, inner ℂ (u i) (u i) = 1)

include hu in
theorem psd {α : Type} [Finite α] (x : α → Tuple R u) :
    (Matrix.of fun a b => k (x a) (x b)).PosSemidef := by
  have he : ∀ᶠ i in cofinite, ∀ a, (x a).2.val i = u i :=
    eventually_all.mpr fun a => (x a).2.property
  have hf : {i | ¬ ∀ a, (x a).2.val i = u i}.Finite := he
  let s := hf.toFinset
  have h (a b : α) : k (x a) (x b) = inner ℂ (x a).1 (x b).1 *
      ∏ i ∈ s, inner ℂ ((x a).2.val i) ((x b).2.val i) := by
    unfold k
    congr 1
    apply tprod_eq_prod
    intro i hi
    have e : ∀ a, (x a).2.val i = u i := by simpa [s] using hi
    rw [e,e,hu]
  simp only [h]
  exact psd_fin x s

def kernel (hu : ∀ i, inner ℂ (u i) (u i) = 1) : Gram.Kernel (Tuple R u) where
  K := k
  nonneg a := by
    have H := (psd hu (fun x : a.support => x.val)).dotProduct_mulVec_nonneg
      (fun x => a x.val)
    have h := (Complex.nonneg_iff.mp H).1
    simp only [dotProduct,mulVec,Pi.star_apply,Matrix.of_apply,Complex.star_def,
      Finset.univ_eq_attach,Finset.mul_sum,mul_comm (k _ _)] at h
    convert h using 2
    unfold Gram.pairing Finsupp.sum
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← Finset.sum_attach]
  hermitian x y := by
    have H := (psd hu (fun b : Bool => if b then x else y)).isHermitian.apply true false
    simpa using H

end
end Level23.Restricted
