module
public import Level23.Span128Effective

/-! A single prime determines both the unique weight and the unique
finite-group action on an irreducible Galois subquotient of a graded object. -/

@[expose] public section
open scoped Classical MonoidAlgebra
namespace Level23.LineB.Density
noncomputable section
open Artin Representation Tate

variable {Γ k V : Type*} [Group Γ] [Finite Γ] [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] {R : Representation k (Γ × kˣ) V}
    (q : Absolute →* Γ) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)

theorem effective_classify (hq : Function.Surjective q) {r : ℕ}
    (hr : Regular coordinates R) (he : Effective R r)
    (hs : IsIrreducible (R.comp (joint q ℓ i))) :
    ∃! C : Fin (r+1) × Representation k Γ V,
      C.2.IsIrreducible ∧ R.comp (joint q ℓ i) = twist C.2 q (power ℓ C.1.val i) := by
  have hd := cyclo_dense q ℓ i hq
  have hR := (irreducible_iff hd hr).mp hs
  have hn : Nontrivial R.asModule := IsSimpleModule.nontrivial k[Γ × kˣ] _
  have : Nontrivial V := R.asModuleEquiv.injective.nontrivial
  obtain ⟨⟨j,ρ⟩,⟨hρ,h⟩,hu⟩ := classify_restriction q ℓ i hq hr hs
  have ew := (restrict_injective hd hr (regular_weight ρ j)).mp h
  have hwr : Effective (weight ρ j) r := ew ▸ he
  obtain ⟨b,hb⟩ := degree_torus hwr
  subst j
  refine ⟨(b,ρ),⟨hρ,h.trans (weight_comp ρ q ℓ i b.val)⟩,?_⟩
  rintro ⟨c,σ⟩ ⟨hσ,a⟩
  have ez := hu ((c.val : ℤ),σ) ⟨hσ,a.trans (weight_comp σ q ℓ i c.val).symm⟩
  have ej : (c.val : ℤ) = (b.val : ℤ) := congrArg Prod.fst ez
  have es : σ = ρ := congrArg Prod.snd ez
  exact Prod.ext (Fin.ext (Int.ofNat_injective ej)) es

/-- An arbitrary subquotient, without a chosen direct summand or projector. -/
theorem effective_subquotient (hq : Function.Surjective q) {r : ℕ}
    (hr : Regular coordinates R) (he : Effective R r)
    (M : Subrepresentation (R.comp (joint q ℓ i))) (N : Subrepresentation M.toRepresentation)
    (hs : N.quotient.IsIrreducible) :
    ∃! C : Fin (r+1) × Representation k Γ (M.toSubmodule ⧸ N.toSubmodule),
      C.2.IsIrreducible ∧ N.quotient = twist C.2 q (power ℓ C.1.val i) := by
  have hd := cyclo_dense q ℓ i hq
  let S := lattice hd hr M
  let T := lattice hd (hr.part S) N
  exact effective_classify q ℓ i hq ((hr.part S).quotient T) ((he.part S).quotient T) hs

theorem graded_classify {A B U : Type} [Group A] [Finite A] [Field B] [CharZero B]
    [AddCommGroup U] [Module B U]
    (f : Absolute →* A) (hf : Function.Surjective f)
    (L : ℕ) [Fact L.Prime] (e : ℤ_[L] →+* B) (ρ : Representation B A U) (s : ℕ)
    (M : Subrepresentation (Cell.graded (ρ.comp f) L s e)) (N : Subrepresentation M.toRepresentation)
    (hs : N.quotient.IsIrreducible) :
    ∃! C : Fin (s+1) × Representation B A (M.toSubmodule ⧸ N.toSubmodule),
      C.2.IsIrreducible ∧ N.quotient = twist C.2 f (power L C.1.val e) := by
  revert hs N M
  rw [← total_comp]
  exact effective_subquotient f L e hf (regular_total ρ s) (effective_total ρ s)

end
end Level23.LineB.Density
