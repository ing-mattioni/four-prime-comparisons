module
public import Level23.UnitaryRestrictedSlots

/-! Replacing each local family by a total family preserves totality of pure tensors. -/
@[expose] public section
open Filter
open scoped Classical
namespace Level23.Restricted
noncomputable section

variable {ι R : Type} {E : ι → Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  {u : ∀ i, E i} (hu : ∀ i, inner ℂ (u i) (u i) = 1)

def Total {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (s : Set V) : Prop :=
  ∀ W : Submodule ℂ V, IsClosed (W : Set V) → s ⊆ W → W = ⊤

private theorem slot_total {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : Set V} (hs : Total s) (L : V →L[ℂ] H)
    (W : Submodule ℂ H) (hc : IsClosed (W : Set H))
    (hw : ∀ z ∈ s, L z ∈ W) (x : V) : L x ∈ W := by
  have he := hs (W.comap L.toLinearMap) (hc.preimage L.continuous) hw
  change x ∈ W.comap L.toLinearMap
  rw [he]
  exact Submodule.mem_top

theorem total {r : Set R} {p : ∀ i, Set (E i)} (hr : Total r) (hp : ∀ i, Total (p i))
    (hbase : ∀ i, u i ∈ p i)
    (W : Submodule ℂ (kernel (R := R) hu).Space)
    (hc : IsClosed (W : Set (kernel (R := R) hu).Space))
    (hw : ∀ x : Tuple R u, x.1 ∈ r → (∀ i, x.2.val i ∈ p i) →
      (kernel hu).generator x ∈ W) :
    W = ⊤ := by
  have he (s : Finset ι) (x : Tuple R u) (hx : ∀ i ∉ s, x.2.val i ∈ p i) :
      (kernel hu).generator x ∈ W := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      obtain ⟨L,hL⟩ := real_slot hu x
      rw [show x = (x.1,x.2) from rfl,← hL]
      apply slot_total hr L W hc
      intro z hz
      rw [hL]
      exact hw _ hz fun i => hx i (Finset.notMem_empty i)
    | @insert i s _ ih =>
      obtain ⟨L,hL⟩ := finite_slot hu x i
      have ha (z) (hz : z ∈ p i) : L z ∈ W := by
        rw [hL]
        apply ih
        intro j hj
        by_cases h : j = i
        · subst j
          simpa [replace] using hz
        · simp only [replace,Function.update_of_ne h]
          exact hx j (by simp [h,hj])
      have hh := slot_total (hp i) L W hc ha (x.2.val i)
      rw [hL] at hh
      simpa [replace] using hh
  apply Gram.Kernel.total _ W hc
  intro x
  have hf : {i | x.2.val i ≠ u i}.Finite := x.2.property
  apply he hf.toFinset
  intro i hi
  have heq : x.2.val i = u i := by simpa using hi
  rw [heq]
  exact hbase i

end
end Level23.Restricted
