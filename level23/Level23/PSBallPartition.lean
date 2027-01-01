module
public import Level23.PlaceWeyl
public import Mathlib.Topology.LocallyConstant.Basic

/-! Compact open subsets of the p-adic chart admit finite disjoint
partitions into balls on which a smooth section is constant. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Metric
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

private theorem disjoint_refinement {ι X : Type} (U : ι → Set X)
    (hu : ∀ i j, U i ⊆ U j ∨ U j ⊆ U i ∨ Disjoint (U i) (U j))
    (S : Set X) (s : Finset ι) (h : S ⊆ ⋃ i ∈ s, U i) :
    ∃ t : Finset ι, (S ⊆ ⋃ i ∈ t, U i) ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (U i) (U j) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hr : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ U i ⊆ U j
    · obtain ⟨i,hi,j,hj,hij,hij'⟩ := hr
      apply ih _ (Finset.erase_ssubset hi)
      intro x hx
      obtain ⟨a,ha,hx'⟩ := Set.mem_iUnion₂.mp (h hx)
      by_cases e : a = i
      · subst a
        exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨hij.symm,hj⟩,hij' hx'⟩
      exact Set.mem_iUnion₂.mpr ⟨a,Finset.mem_erase.mpr ⟨e,ha⟩,hx'⟩
    refine ⟨s,h,fun i hi j hj hij => ?_⟩
    rcases hu i j with he|he|he
    · exact (hr ⟨i,hi,j,hj,hij,he⟩).elim
    · exact (hr ⟨j,hj,i,hi,hij.symm,he⟩).elim
    exact he

variable {v : Place}
local instance partFact (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

theorem chart_partition (S : Set (localRing v)) (hc : IsCompact S) (ho : IsOpen S)
    (F : localRing v → ℂ) (hf : IsLocallyConstant F) :
    ∃ (r : S → (localRing v)ˣ) (s : Finset S),
      (S ⊆ ⋃ a ∈ s, ball a.val ‖(r a).val‖) ∧
      (∀ a x, x ∈ ball a.val ‖(r a).val‖ → x ∈ S ∧ F x = F a.val) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (ball a.val ‖(r a).val‖)
        (ball b.val ‖(r b).val‖) := by
  have hn (a : S) : ∃ t : (localRing v)ˣ, ∀ x ∈ ball a.val ‖t.val‖,
      x ∈ S ∧ F x = F a.val := by
    have H : ∀ᶠ x in 𝓝 a.val, x ∈ S ∧ F x = F a.val :=
      Filter.Eventually.and (ho.mem_nhds a.property) (hf.eventually_eq _)
    obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp H
    obtain ⟨t,ht,ht'⟩ := NormedField.exists_norm_lt (localRing v) hε
    exact ⟨Units.mk0 t (norm_pos_iff.mp ht),fun _ hx => h (lt_trans (mem_ball.mp hx) ht')⟩
  choose r hr using hn
  let U (a : S) := ball a.val ‖(r a).val‖
  have h : S ⊆ ⋃ a, U a := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    exact mem_ball_self (norm_pos_iff.mpr (r ⟨x,hx⟩).ne_zero)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball) h
  obtain ⟨t,ht,hd⟩ := disjoint_refinement U
    (fun _ _ => IsUltrametricDist.ball_subset_trichotomy _ _ _ _) S s hs
  exact ⟨r,t,ht,hr,hd⟩

end
end Level23.Adelic.Principal
