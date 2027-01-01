module
public import Level23.UnitaryRestricted
public import Level23.UnitarySlot

/-! Continuity and linearity in every slot of the restricted tensor product. -/
@[expose] public section
open Filter
open scoped Classical
namespace Level23.Restricted
noncomputable section

variable {ι R : Type} {E : ι → Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  {u : ∀ i, E i} (hu : ∀ i, inner ℂ (u i) (u i) = 1)

def replace (x : Tuple R u) (i : ι) (z : E i) : Tuple R u :=
  (x.1,⟨Function.update x.2.val i z,by
    filter_upwards [x.2.property,show {i}ᶜ ∈ (cofinite : Filter ι) by simp] with j hj h
    change j ≠ i at h
    rw [Function.update_of_ne h,hj]⟩)

theorem real_slot (x : Tuple R u) :
    ∃ L : R →L[ℂ] (kernel (R := R) hu).Space, ∀ z, L z = (kernel hu).generator (z,x.2) := by
  let c := ∏' i, inner ℂ (x.2.val i) (x.2.val i)
  refine ⟨Gram.slot (fun z : R => (kernel hu).generator (z,x.2)) c ?_,fun _ => rfl⟩
  intro z w
  rw [Gram.Kernel.inner_generator]
  exact mul_comm _ _

theorem finite_slot (x : Tuple R u) (i : ι) :
    ∃ L : E i →L[ℂ] (kernel (R := R) hu).Space, ∀ z,
      L z = (kernel hu).generator (replace x i z) := by
  have hf : {j | x.2.val j ≠ u j}.Finite := x.2.property
  let s := hf.toFinset.erase i
  have hi : i ∉ s := Finset.notMem_erase i _
  let c := inner ℂ x.1 x.1 * ∏ j ∈ s, inner ℂ (x.2.val j) (x.2.val j)
  refine ⟨Gram.slot (fun z => (kernel hu).generator (replace x i z)) c ?_,fun _ => rfl⟩
  intro z w
  rw [Gram.Kernel.inner_generator]
  change k (replace x i z) (replace x i w) = _
  unfold k
  rw [tprod_eq_prod (s := insert i s)]
  · rw [Finset.prod_insert hi]
    have he (j) (hj : j ∈ s) :
        inner ℂ ((replace x i z).2.val j) ((replace x i w).2.val j) =
          inner ℂ (x.2.val j) (x.2.val j) := by
      have h := (Finset.mem_erase.mp hj).1
      simp only [replace,Function.update_of_ne h]
    rw [Finset.prod_congr rfl he]
    simp only [replace,Function.update_self,c]
    ac_rfl
  · intro j hj
    have h : j ≠ i := fun e => hj (Finset.mem_insert.mpr (.inl e))
    have hj' : j ∉ s := fun hs => hj (Finset.mem_insert.mpr (.inr hs))
    have he : x.2.val j = u j := by simpa [s,h] using hj'
    simp only [replace,Function.update_of_ne h,he,hu]

end
end Level23.Restricted
