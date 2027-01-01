module
public import Level23.AutomorphicOrbit
public import Level23.HeckeOrbit

/-!
An algebraically irreducible quotient of the cyclic adelic representation.
The quotient map intertwines the full adelic action. The image of the lift
is nonzero, retains the level and weight, and satisfies the same Hecke
equation at every prime, including the prime of the level.
-/
@[expose] public section

open NumberField UpperHalfPlane OMA.Mo131814
open scoped MonoidAlgebra Classical
namespace Level23.Adelic.Automorphic
noncomputable section

/-- Fixed-coset Hecke equation on the cyclic representation. -/
theorem hecke (p : ℕ) (hp : p.Prime) :
    ∑ i : HeckeIndices p, action (Orbit.fixedShift p hp i) generator =
      ((Real.sqrt p : ℂ) * ((@rootCount p ⟨hp⟩ : ℂ) - 1)) • generator := by
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sum,Finset.sum_apply]
  exact Orbit.root_count_convolution p hp x

/-- Choose one maximal proper submodule of the cyclic group algebra module. -/
def maximal : Submodule ℂ[G A] action.asModule :=
  (Cyclic.exists_maximal regular lift nonzero).choose

theorem maximal_spec : IsCoatom maximal :=
  (Cyclic.exists_maximal regular lift nonzero).choose_spec

abbrev Q := Cyclic.target regular lift maximal
abbrev π := Cyclic.quotient regular lift maximal
abbrev project : action.IntertwiningMap π := Cyclic.projection regular lift maximal
abbrev vector : Q := project generator

set_option backward.isDefEq.respectTransparency false in
theorem irreducible : π.IsIrreducible :=
  Cyclic.irreducible regular lift maximal maximal_spec

theorem surjective : Function.Surjective project :=
  Cyclic.surjective regular lift maximal

theorem intertwines (g : G A) (f : space) : project (action g f) = π g (project f) :=
  Representation.IntertwiningMap.isIntertwining action π project g f

theorem vector_ne_zero : vector ≠ 0 :=
  Cyclic.image_ne_zero regular lift maximal maximal_spec

theorem quotient_fixed (k : G A) (ha : arch k = 1) (hk : finitePart k ∈ K1) :
    π k vector = vector := by
  rw [vector, ← intertwines, fixed k ha hk]

theorem quotient_weight (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    π (join k 1) vector = ((Real.sqrt k.det.val : ℂ) / denom k I) • vector := by
  rw [vector, ← intertwines, weight_one k hp hk, map_smul]

theorem quotient_central (w : Q) (u : Aˣ) : π (scalar2 u) w = central u • w := by
  obtain ⟨f,rfl⟩ := surjective w
  rw [← intertwines, central_character, map_smul]

theorem quotient_hecke (p : ℕ) (hp : p.Prime) :
    ∑ i : HeckeIndices p, π (Orbit.fixedShift p hp i) vector =
      ((Real.sqrt p : ℂ) * ((@rootCount p ⟨hp⟩ : ℂ) - 1)) • vector := by
  simp_rw [vector, ← intertwines]
  rw [← map_sum, hecke, map_smul]

end
end Level23.Adelic.Automorphic
