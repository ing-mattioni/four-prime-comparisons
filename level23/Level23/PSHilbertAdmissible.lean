module
public import Level23.PSAction
public import Level23.PSLevelSum
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex

/-! No new fixed vectors appear in the Hilbert completion.
Average a smooth approximant over its finite orbit under a compact open
subgroup. These averages lie in a fixed finite-dimensional subspace. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Metric
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

local instance instPrimePSHilbertAdm (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

namespace Param
variable {v : Place} (P : Param v)

def hilbertInvariants (K : Subgroup (Mat v)) : Submodule ℂ P.H where
  carrier := {x | ∀ k ∈ K, P.π k x = x}
  add_mem' := by
    intro x y hx hy k hk
    rw [map_add,hx k hk,hy k hk]
  zero_mem' := by intro k _; rw [map_zero]
  smul_mem' := by
    intro a x hx k hk
    rw [map_smul,hx k hk]

theorem embed_fixed (K : Subgroup (Mat v)) (f : P.smooth) :
    P.embed f ∈ P.hilbertInvariants K ↔ f ∈ P.invariants K := by
  constructor
  · intro h g k hk
    have he := h k hk
    rw [P.π_embed] at he
    exact congrFun (congrArg Subtype.val (P.injective he)) g
  intro h k hk
  rw [P.π_embed]
  exact congrArg P.embed (Subtype.ext (funext fun g => h g k hk))

theorem compact_fixed (K : Subgroup (Mat v)) (ho : IsOpen (K : Set (Mat v)))
    (hc : IsCompact (K : Set (Mat v))) (x : P.H) (hx : x ∈ P.hilbertInvariants K) :
    x ∈ (P.invariants K).map P.embed := by
  let _ := P.admissible K ho
  have hw := ((P.invariants K).map P.embed).closed_of_finiteDimensional
  apply hw.closure_eq.subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨f,rfl⟩,hf⟩ := Metric.mem_closure_iff.mp (P.dense x) ε hε
  obtain ⟨s,hs,hk,hm⟩ := P.orbit_sum K hc f
  have hball (t : P.smooth) (ht : t ∈ s) : P.embed t ∈ ball x ε := by
    obtain ⟨k,hk',rfl⟩ := hk t ht
    rw [mem_ball,dist_comm,← P.π_embed]
    calc
      dist x (P.π k (P.embed f)) = dist (P.π k x) (P.π k (P.embed f)) := by rw [hx k hk']
      _ = dist x (P.embed f) := (P.π k).isometry.dist_eq _ _
      _ < ε := hf
  let w : P.smooth → ℝ := fun _ => 1
  have hp : 0 < ∑ t ∈ s, w t := by simpa [w] using hs
  have hdist : s.centerMass w P.embed ∈ ball x ε :=
    (convex_ball x ε).centerMass_mem (fun _ _ => zero_le_one) hp hball
  refine ⟨s.centerMass w P.embed,?_,by rw [dist_comm]; exact hdist⟩
  change _ ∈ (P.invariants K).map P.embed
  rw [Finset.centerMass,← Complex.coe_smul]
  apply Submodule.smul_mem
  simp only [w,one_smul]
  exact ⟨_,hm,map_sum P.embed (fun t => t) s⟩

theorem hilbert_fixed (K : Subgroup (Mat v)) (ho : IsOpen (K : Set (Mat v))) :
    P.hilbertInvariants K = (P.invariants K).map P.embed := by
  apply le_antisymm
  · intro x hx
    let V := levelP v ⊓ K
    have hc : IsCompact (V : Set (Mat v)) :=
      (levelP_compact v).inter_right (K.isClosed_of_isOpen ho)
    have hV : x ∈ P.hilbertInvariants V := fun k hk => hx k hk.2
    obtain ⟨f,_,rfl⟩ := P.compact_fixed V ((levelP_open v).inter ho) hc x hV
    exact ⟨f,(P.embed_fixed K f).mp hx,rfl⟩
  rintro _ ⟨f,hf,rfl⟩
  exact (P.embed_fixed K f).mpr hf

theorem hilbert_admissible (K : Subgroup (Mat v)) (ho : IsOpen (K : Set (Mat v))) :
    FiniteDimensional ℂ (P.hilbertInvariants K) := by
  let _ := P.admissible K ho
  rw [P.hilbert_fixed K ho]
  infer_instance

theorem smooth_vectors (x : P.H) :
    (∃ K : Subgroup (Mat v), IsOpen (K : Set (Mat v)) ∧ ∀ k ∈ K, P.π k x = x) ↔
      x ∈ LinearMap.range P.embed := by
  constructor
  · rintro ⟨K,hK,hx⟩
    change x ∈ P.hilbertInvariants K at hx
    rw [P.hilbert_fixed K hK] at hx
    obtain ⟨f,_,rfl⟩ := hx
    exact ⟨f,rfl⟩
  rintro ⟨f,rfl⟩
  obtain ⟨K,hK,hf⟩ := P.smooth_open f
  exact ⟨K,hK,(P.embed_fixed K f).mpr hf⟩

end Param
end
end Level23.Adelic.Principal
