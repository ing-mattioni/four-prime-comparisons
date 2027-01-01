module
public import Level23.SplBridgeRank

/-! The converse criterion works over any field and for any group. -/
@[expose] public section
open Module Representation
open scoped MonoidAlgebra
namespace Level23.LineB.Character
noncomputable section

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V)

def matrixSpace := Submodule.span k (Set.range ρ)

theorem irreducible_of_matrixSpace [Nontrivial V] (h : matrixSpace ρ = ⊤) :
    ρ.IsIrreducible := by
  let _ : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥,⊤,fun he => ?_⟩
    exact (bot_ne_top : (⊥ : Submodule k V) ≠ ⊤) (congrArg Subrepresentation.toSubmodule he)
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W.toSubmodule ≠ ⊥ from fun he => hW (Subrepresentation.toSubmodule_injective he))
  have hi (T : End k V) (ht : T ∈ matrixSpace ρ) : T x ∈ W.toSubmodule := by
    induction ht using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g,rfl⟩ := hy
      exact W.apply_mem_toSubmodule g hx
    | zero => exact W.toSubmodule.zero_mem
    | add f g _ _ hf hg => exact W.toSubmodule.add_mem hf hg
    | smul a f _ hf => exact W.toSubmodule.smul_mem a hf
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one k hx0
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro y _
  have hy := hi (f.smulRight y) (by rw [h]; exact Submodule.mem_top)
  simpa only [LinearMap.smulRight_apply,hf,one_smul] using hy

variable [FiniteDimensional k V]

theorem matrixSpace_top (h : finrank k (translates ρ.character) = (finrank k V)^2) :
    matrixSpace ρ = ⊤ := by
  let T := (coefficients ρ).comp (matrixSpace ρ).subtype
  have he : translates ρ.character ≤ LinearMap.range T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact ⟨⟨ρ g,Submodule.subset_span (Set.mem_range_self g)⟩,coefficients_apply ρ g⟩
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  have hd : finrank k (End k V) = (finrank k V)^2 := by
    rw [pow_two]
    exact Module.finrank_linearMap k k V V
  rw [hd,← h]
  exact (Submodule.finrank_mono he).trans (LinearMap.finrank_range_le T)

theorem irreducible_iff [Nontrivial V] [IsAlgClosed k] :
    ρ.IsIrreducible ↔ finrank k (translates ρ.character) = (finrank k V)^2 :=
  ⟨fun _ => square_rank ρ,fun h => irreducible_of_matrixSpace ρ (matrixSpace_top ρ h)⟩

end
end Level23.LineB.Character
