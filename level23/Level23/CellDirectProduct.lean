module
public import Level23.CellDirectPolynomial

/-! Local Euler determinants of finite products on the original space
of invariants. The summands may have different dimensions and actions. -/
@[expose] public section
open Module
open scoped Classical
namespace Level23.LineB.Local
noncomputable section

variable {k G ι : Type*} [Field k] [Group G] {V : ι → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    (R : Representation k G ((j : ι) → V j))
    (ρ : ∀ j, Representation k G (V j))
    (h : ∀ g x j, R g x j = ρ j g (x j))
    (I : Subgroup G)

include h in
theorem component_fixed (x : ∀ j, V j) :
    x ∈ inv R I ↔ ∀ j, x j ∈ inv (ρ j) I := by
  constructor
  · intro hx j t
    change ρ j t.val (x j) = x j
    rw [← h]
    exact congrFun (hx t) j
  intro hx t
  change R t.val x = x
  exact funext fun j => (h _ _ _).trans (hx j t)

def fixedProduct : inv R I ≃ₗ[k] ((j : ι) → inv (ρ j) I) where
  toFun x j := ⟨x.val j,(component_fixed R ρ h I x.val).mp x.property j⟩
  invFun x := ⟨fun j => (x j).val,(component_fixed R ρ h I _).mpr fun j => (x j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι] [∀ j, FiniteDimensional k (V j)]

include h in
theorem product_factor (g : G) (hs : ∀ j, ∀ x ∈ inv (ρ j) I, ρ j g x ∈ inv (ρ j) I) :
    ∃ ht : ∀ x ∈ inv R I, R g x ∈ inv R I,
      factor R I g ht = ∏ j, factor (ρ j) I g (hs j) := by
  have ht : ∀ x ∈ inv R I, R g x ∈ inv R I := by
    intro x hx
    apply (component_fixed R ρ h I _).mpr
    intro j
    rw [h]
    exact hs j _ ((component_fixed R ρ h I _).mp hx j)
  let e := fixedProduct R ρ h I
  let T := fun j => (ρ j g).restrict (hs j)
  have hc : ∀ x j, e.conj ((R g).restrict ht) x j = T j (x j) := by
    intro x j
    apply Subtype.ext
    exact h g (e.symm x).val j
  refine ⟨ht,?_⟩
  rw [factor,← e.charpoly_conj,component_charpoly _ T _ hc,reverse_product]
  rfl

end
end Level23.LineB.Local
