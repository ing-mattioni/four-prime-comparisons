module
public import Level23.CellGraded

/-! No mixing across Tate weights. The ungraded representation may itself
be reducible and may have repeated constituents. -/
@[expose] public section
open Representation
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin ArtinMotive LineB.Tate

variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    (ρ : Representation k Absolute V) (ℓ r : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)
    (hρ : (Set.range ρ).Finite)
    (W : Subrepresentation (graded ρ ℓ r i)) (hs : W.toRepresentation.IsIrreducible)

include hs in
omit [CharZero k] in
theorem active_coordinate :
    ∃ (j : Fin (r+1)) (x : W.toSubmodule), x.val j ≠ 0 := by
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((LineB.Corner.irreducible_iff W).mp hs).1
  by_contra! h
  exact h0 (funext fun j => h j ⟨x,hx⟩)

include hs in
omit [CharZero k] in
theorem active_injective (j : Fin (r+1)) (x : W.toSubmodule) (hx : x.val j ≠ 0) :
    Function.Injective (project W j) := by
  apply (IsIrreducible.injective_or_eq_zero (project W j)).resolve_right
  intro hz
  have he : project W j x = 0 := by rw [hz]; rfl
  exact hx he

include hρ in
theorem supported_of_injective (j : Fin (r+1)) (hp : Function.Injective (project W j)) :
    Supported W j := by
  obtain ⟨g,a,ha,hg⟩ := scalar_frobenius ρ ℓ i hρ
  intro x b hb
  have hscalar : W.toRepresentation g x = (a : k)^j.val • x := by
    apply hp
    rw [map_smul]
    exact hg _ _
  have hx : (a : k)^b.val • x.val b = (a : k)^j.val • x.val b := by
    rw [← hg b.val (x.val b)]
    exact congrArg (fun y : W.toSubmodule => y.val b) hscalar
  by_contra hn
  have he := smul_left_injective k hn hx
  exact hb (Fin.ext (Nat.pow_right_injective ha (by exact_mod_cast he)))

include hs in
omit [CharZero k] in
theorem coordinate_model (j : Fin (r+1)) (hp : Function.Injective (project W j)) :
    ∃ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible ∧
      Nonempty (W.toRepresentation.Equiv (cyclotomic U.toRepresentation ℓ j.val i)) := by
  let U := twistLattice ρ (MonoidHom.id Absolute) (power ℓ j.val i)
      Function.surjective_id (project W j).range
  have e : W.toRepresentation.Equiv (cyclotomic U.toRepresentation ℓ j.val i) :=
    Artin.CubicFamily.Split.rangeEquiv (project W j) hp
  exact ⟨U,(cyclotomic_simple _ _ _ _).mp ((CubicProjector.equiv_simple e).mp hs),⟨e⟩⟩

include hs hρ in
theorem graded_simple :
    ∃! j : Fin (r+1), Supported W j ∧
      ∃ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible ∧
        Nonempty (W.toRepresentation.Equiv (cyclotomic U.toRepresentation ℓ j.val i)) := by
  obtain ⟨j,x,hx⟩ := active_coordinate ρ ℓ r i W hs
  have hp := active_injective ρ ℓ r i W hs j x hx
  refine ⟨j,⟨supported_of_injective ρ ℓ r i hρ W j hp,coordinate_model ρ ℓ r i W hs j hp⟩,?_⟩
  intro b hb
  exact by_contra fun h => hx (hb.1 x j (Ne.symm h))

end
end Level23.Cell
