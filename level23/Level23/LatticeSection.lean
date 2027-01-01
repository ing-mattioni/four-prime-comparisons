module
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! A measurable fundamental domain inside a specified finite-volume cover. -/
@[expose] public section
open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped ENNReal Pointwise
namespace Level23.Lattice
noncomputable section

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (Γ : Subgroup H)
  [Countable Γ]

def Section (D : Set H) : Prop := ∀ x : H, ∃! γ : Γ, (γ : H) * x ∈ D

theorem section_exists (U : Set H) (ho : IsOpen U) (hu : 1 ∈ U)
    (hu' : ∀ γ : Γ, (γ : H) ∈ U → (γ : H) = 1)
    (S : Set H) (hm : MeasurableSet S) (hc : ∀ x : H, ∃ γ : Γ, (γ : H) * x ∈ S) :
    ∃ D : Set H, MeasurableSet D ∧ D ⊆ S ∧ Section Γ D := by
  classical
  have hn (x : H) : ∃ V : Set H, IsOpen V ∧ x ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, a / b ∈ U := by
    have h : {p : H × H | p.1 / p.2 ∈ U} ∈ 𝓝 (x,x) :=
      (ho.preimage (continuous_fst.div' continuous_snd)).mem_nhds (by simpa using hu)
    rw [nhds_prod_eq] at h
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp h
    exact ⟨interior (A ∩ B),isOpen_interior,mem_interior_iff_mem_nhds.mpr (inter_mem hA hB),
      fun a ha b hb => hAB (Set.mk_mem_prod (interior_subset ha).1 (interior_subset hb).2)⟩
  choose V hv hvx hv' using hn
  obtain ⟨s,hs,hcover⟩ := TopologicalSpace.countable_cover_nhds (fun x => (hv x).mem_nhds (hvx x))
  have hns : s.Nonempty := by
    by_contra! h
    simp [h] at hcover
    exact Set.univ_nonempty.ne_empty hcover.symm
  obtain ⟨v,hvseq⟩ := hs.exists_eq_range hns
  let W (n : ℕ) := S ∩ V (v n)
  have hw (n) : MeasurableSet (W n) := hm.inter (hv _).measurableSet
  have hex (x : H) : ∃ n : ℕ, ∃ γ : Γ, (γ : H) * x ∈ W n := by
    obtain ⟨γ,hγ⟩ := hc x
    have m : (γ : H) * x ∈ ⋃ y ∈ s, V y := by rw [hcover]; trivial
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp m
    rw [hvseq] at hy
    obtain ⟨n,rfl⟩ := hy
    exact ⟨n,γ,hγ,hxy⟩
  let D := ⋃ n, W n \ ⋃ m < n, ⋃ γ : Γ, (fun x => (γ : H) * x) ⁻¹' W m
  have hd (x) : x ∈ D ↔ ∃ n, x ∈ W n ∧ ∀ m < n, ∀ γ : Γ, (γ:H) * x ∉ W m := by
    simp [D]
  refine ⟨D,MeasurableSet.iUnion fun n => (hw n).diff (MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun γ =>
      (hw m).preimage (measurable_const.mul measurable_id)),?_,?_⟩
  · intro x hx
    obtain ⟨_,h,_⟩ := (hd x).mp hx
    exact h.1
  intro x
  let n := Nat.find (hex x)
  obtain ⟨γ,hγ⟩ := Nat.find_spec (hex x)
  refine ⟨γ,(hd _).mpr ⟨n,hγ,?_⟩,?_⟩
  · intro m hm δ hδ
    exact Nat.find_min (hex x) hm ⟨δ * γ,by simpa [mul_assoc] using hδ⟩
  · intro δ hδ
    obtain ⟨m,hm,hl⟩ := (hd _).mp hδ
    have he : n = m := le_antisymm (Nat.find_min' (hex x) ⟨δ,hm⟩) (le_of_not_gt fun h =>
      hl n h (γ * δ⁻¹) (by simpa [← mul_assoc,n] using hγ))
    subst m
    have h := hv' (v n) _ hm.2 _ hγ.2
    rw [mul_div_mul_right_eq_div] at h
    exact Subtype.ext (div_eq_one.mp (hu' (δ / γ) h))

end
end Level23.Lattice
