module
public import Level23.Span128Simple
public import Level23.Span128Graded

/-! Reconstruction on the literal representation space at one prime.
The group action and signed exponent are unique, not just up to conjugacy,
once the representation of the absolute Galois group and quotient map are fixed. -/
@[expose] public section
open scoped Classical
namespace Level23.LineB.Density
noncomputable section
open Artin Representation Tate

variable {V k H G ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Group H] [Group G]

theorem restrict_injective {R S : Representation k G V} {q : H →* G} {x : G → ι → k}
    (hd : Dense q x) (hR : Regular x R) (hS : Regular x S) :
    R.comp q = S.comp q ↔ R = S := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  exact (intertwines_iff hd hR hS LinearMap.id).mp
    (fun a v => congrArg (fun T : Representation k H V => T a v) h) g

variable {Γ : Type*} [Group Γ] [Finite Γ] [CharZero k] [Nontrivial V]
    (q : Absolute →* Γ) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)

omit [Finite Γ] [CharZero k] [Nontrivial V] in
theorem weight_injective (ρ σ : Representation k Γ V) (j : ℤ)
    (e : weight ρ j = weight σ j) : ρ = σ := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  have he := congrArg (fun T : Representation k (Γ × kˣ) V => T (g,1) v) e
  simpa only [weight_apply,Units.val_one,one_zpow,one_smul] using he

theorem classify_restriction (hq : Function.Surjective q)
    {R : Representation k (Γ × kˣ) V} (hr : Regular coordinates R)
    (hs : IsIrreducible (R.comp (joint q ℓ i))) :
    ∃! C : ℤ × Representation k Γ V,
      C.2.IsIrreducible ∧ R.comp (joint q ℓ i) = (weight C.2 C.1).comp (joint q ℓ i) := by
  have hd := cyclo_dense q ℓ i hq
  obtain ⟨j,⟨ρ,hρ,e⟩,hu⟩ := classify hr ((irreducible_iff hd hr).mp hs)
  refine ⟨(j,ρ),⟨hρ,congrArg (fun T : Representation k (Γ × kˣ) V => T.comp (joint q ℓ i)) e⟩,?_⟩
  rintro ⟨r,σ⟩ ⟨hσ,a⟩
  have he := (restrict_injective hd hr (regular_weight σ r)).mp a
  obtain rfl : r = j := hu r ⟨σ,hσ,he⟩
  exact Prod.ext rfl (weight_injective σ ρ r (he.symm.trans e))

end
end Level23.LineB.Density
