module
public import Level23.SplBridgeSingleton

/-! A finite criterion. After fixing the irreducible representation, one
array of n² group elements suffices for all proposed decompositions. -/
@[expose] public section
open Module Representation
namespace Level23.LineB.Character
noncomputable section

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V)

def evalGrid {ι : Type*} (s : ι → G) : End k V →ₗ[k] (ι → k) where
  toFun T i := coefficients ρ T (s i)
  map_add' T U := by ext i; rw [map_add,Pi.add_apply,Pi.add_apply]
  map_smul' c T := by ext i; rw [map_smul,Pi.smul_apply,Pi.smul_apply,RingHom.id_apply]

theorem evalGrid_injective {ι : Type*} {s : ι → G}
    (h : Submodule.span k (Set.range (ρ ∘ s)) = ⊤) :
    Function.Injective (evalGrid ρ s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro T ht
  apply trace_nondegenerate
  intro S
  have hs : S ∈ Submodule.span k (Set.range (ρ ∘ s)) := by rw [h]; exact Submodule.mem_top
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact congrFun ht i
  | zero => rw [mul_zero,map_zero]
  | add x y _ _ hx hy => rw [mul_add,map_add,hx,hy,zero_add]
  | smul a x _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]

theorem probes [IsAlgClosed k] [ρ.IsIrreducible] :
    ∃ s : Fin (finrank k V ^ 2) → G, Function.Injective s ∧
      ∀ ψ : G → k, FiniteDimensional k (translates ψ) →
      (∀ i j, ρ.character (s i * s j) = ψ (s i * s j)) →
      finrank k V ^ 2 ≤ finrank k (translates ψ) := by
  classical
  obtain ⟨ι,s,hsi,hsp,hli⟩ := exists_linearIndependent' k ρ
  have hs : Submodule.span k (Set.range (ρ ∘ s)) = ⊤ :=
    hsp.trans (matrixSpace_top ρ (square_rank ρ))
  let _ := hli.finite
  let _ := Fintype.ofFinite ι
  have hc : Fintype.card ι = finrank k V ^ 2 := by
    rw [← finrank_eq_card_basis (Module.Basis.mk hli hs.ge),pow_two]
    exact Module.finrank_linearMap k k V V
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨s ∘ e,hsi.comp e.injective,?_⟩
  intro ψ hf hm
  let U : ι → translates ψ := fun i =>
    ⟨fun g => ψ (s i * g),Submodule.subset_span (Set.mem_range_self (s i))⟩
  let L : translates ψ →ₗ[k] (ι → k) :=
    { toFun := fun f j => f.val (s j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : L ∘ U = evalGrid ρ s ∘ (ρ ∘ s) := by
    ext i j
    change ψ (s i * s j) = coefficients ρ (ρ (s i)) (s j)
    rw [coefficients_apply]
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    exact (hm a b).symm
  have hu : LinearIndependent k U := by
    apply LinearIndependent.of_comp L
    rw [he]
    exact hli.map' _ (LinearMap.ker_eq_bot.mpr (evalGrid_injective ρ hs))
  exact hc.ge.trans hu.fintype_card_le_finrank

end
end Level23.LineB.Character
