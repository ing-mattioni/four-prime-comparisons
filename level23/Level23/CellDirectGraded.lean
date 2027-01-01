module
public import Level23.CellDirectProduct
public import Level23.CellGraded
public import Level23.CellLocal

/-! The Euler polynomial of the full graded representation on absolute
inertia invariants agrees with the product of the shifted factors. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin LineB Reciprocity

variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    (ρ : Representation k Absolute V) [FiniteDimensional k V]
    (ℓ r : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)

omit [CharZero k] in
theorem graded_factor (I : Subgroup Absolute) (g : Absolute)
    (hs : ∀ j : Fin (r+1), ∀ x ∈ Local.inv (cyclotomic ρ ℓ j.val i) I,
      cyclotomic ρ ℓ j.val i g x ∈ Local.inv (cyclotomic ρ ℓ j.val i) I) :
    ∃ ht : ∀ x ∈ Local.inv (graded ρ ℓ r i) I,
      graded ρ ℓ r i g x ∈ Local.inv (graded ρ ℓ r i) I,
      Local.factor (graded ρ ℓ r i) I g ht =
        ∏ j : Fin (r+1), Local.factor (cyclotomic ρ ℓ j.val i) I g (hs j) :=
  Local.product_factor (V := fun _ : Fin (r+1) => V) (graded ρ ℓ r i)
    (fun j => cyclotomic ρ ℓ j.val i) (graded_apply ρ ℓ r i) I g hs

omit [CharZero k] in
theorem graded_match (σ : k →+* ℂ) (D : ℕ → Factors)
    (h : ∀ j : ℕ, LocalMatch (cyclotomic ρ ℓ j i) σ ℓ (D j))
    (A : Factors) (hA : ∀ p : Nat.Primes, A.poly p = ∏ j : Fin (r+1), (D j.val).poly p) :
    LocalMatch (graded ρ ℓ r i) σ ℓ A := by
  intro p hne Q _ _
  refine ⟨(h 0 p hne Q).1,?_⟩
  intro g hg
  choose hs he using fun j : Fin (r+1) => (h j.val p hne Q).2 g hg
  obtain ⟨ht,hh⟩ := graded_factor ρ ℓ r i _ g hs
  refine ⟨ht,?_⟩
  rw [hh,hA]
  change Polynomial.mapRingHom σ _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => he j

omit [CharZero k] in
theorem graded_cells (σ : k →+* ℂ) (D : Factors)
    (h : ∀ j : ℕ, LocalMatch (cyclotomic ρ ℓ j i) σ ℓ (tate D j)) :
    LocalMatch (graded ρ ℓ r i) σ ℓ (cells r D) := by
  refine graded_match ρ ℓ r i σ (tate D) h (cells r D) fun p => ?_
  exact (Fin.prod_univ_eq_prod_range (fun j => (tate D j).poly p) (r+1)).symm

end
end Level23.Cell
