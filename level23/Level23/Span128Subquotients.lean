module
public import Level23.Span128Density
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Pi

/-! Regularity is stable under finite sums and subquotients. In the
presence of density, subquotients of a restriction come from the group
itself, with the original vector spaces and the original quotient maps. -/

@[expose] public section
open scoped Classical
namespace Level23.LineB.Density
noncomputable section
open Representation MvPolynomial

variable {k G H ι V : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] {q : H →* G} {x : G → ι → k}
    {ρ : Representation k G V}

theorem Regular.part (hρ : Regular x ρ) (M : Subrepresentation ρ) :
    Regular x M.toRepresentation := by
  intro v φ
  obtain ⟨ψ,rfl⟩ := φ.exists_extend
  exact hρ v.val ψ

theorem Regular.quotient (hρ : Regular x ρ) (M : Subrepresentation ρ) :
    Regular x M.quotient := by
  intro v φ
  obtain ⟨w,rfl⟩ := M.toSubmodule.mkQ_surjective v
  exact hρ w (φ.comp M.toSubmodule.mkQ)

theorem part_comp (hd : Dense q x) (hρ : Regular x ρ)
    (M : Subrepresentation (ρ.comp q)) :
    ((lattice hd hρ M).toRepresentation.comp q) = M.toRepresentation := rfl

theorem quotient_comp (hd : Dense q x) (hρ : Regular x ρ)
    (M : Subrepresentation (ρ.comp q)) :
    ((lattice hd hρ M).quotient.comp q) = M.quotient := rfl

theorem part_simple (hd : Dense q x) (hρ : Regular x ρ)
    (M : Subrepresentation (ρ.comp q)) :
    M.toRepresentation.IsIrreducible ↔ (lattice hd hρ M).toRepresentation.IsIrreducible :=
  irreducible_iff hd (hρ.part (lattice hd hρ M))

theorem quotient_simple (hd : Dense q x) (hρ : Regular x ρ)
    (M : Subrepresentation (ρ.comp q)) :
    M.quotient.IsIrreducible ↔ (lattice hd hρ M).quotient.IsIrreducible :=
  irreducible_iff hd (hρ.quotient (lattice hd hρ M))

/-- The subquotient M/N with M,N chosen only after restriction. -/
theorem subquotient (hd : Dense q x) (hρ : Regular x ρ)
    (M : Subrepresentation (ρ.comp q)) (N : Subrepresentation M.toRepresentation) :
    ∃ τ : Representation k G (M.toSubmodule ⧸ N.toSubmodule),
      Regular x τ ∧ τ.comp q = N.quotient ∧
        (N.quotient.IsIrreducible ↔ τ.IsIrreducible) := by
  have hm := hρ.part (lattice hd hρ M)
  exact ⟨(lattice hd hm N).quotient,hm.quotient (lattice hd hm N),rfl,quotient_simple hd hm N⟩

section
variable {J : Type*} {U : J → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module k (U j)]

def family (R : ∀ j, Representation k G (U j)) :
    Representation k G ((j : J) → U j) where
  toFun g := LinearMap.pi fun j => (R j g).comp (LinearMap.proj j)
  map_one' := by
    apply LinearMap.ext
    intro v
    funext j
    change R j 1 (v j) = v j
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext j
    change R j (g*h) (v j) = R j g (R j h (v j))
    rw [map_mul]; rfl

theorem regular_family [Fintype J] (R : ∀ j, Representation k G (U j))
    (hR : ∀ j, Regular x (R j)) :
    Regular x (family R) := by
  intro v φ
  choose p hp using fun j => hR j (v j) (φ.comp (LinearMap.single k U j))
  refine ⟨∑ j, p j,fun g => ?_⟩
  rw [map_sum]
  simp only [hp,LinearMap.comp_apply,LinearMap.single_apply]
  rw [← map_sum]
  exact congrArg φ (LinearMap.sum_single_apply U (family R g v))

end
end
end Level23.LineB.Density
