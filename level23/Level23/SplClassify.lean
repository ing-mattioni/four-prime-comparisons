module
public import Level23.SplShapes

/-! Classification of all simple subspaces, including the mixed planes.
Schur's lemma is applied only after identifying both slots with the
same absolutely simple standard representation. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Representation
variable {m : Parameter} {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
theorem eq_of_inclusion {W U : Sub m k} (hn : W.toSubmodule ≠ ⊥)
    (hu : U.toRepresentation.IsIrreducible) (h : W.toSubmodule ≤ U.toSubmodule) : W = U :=
  Subrepresentation.toSubmodule_injective
    ((((LineB.Corner.irreducible_iff U).mp hu).2 W.toSubmodule h
      (fun g _ hx => W.apply_mem_toSubmodule g hx)).resolve_left hn)

namespace Proj
variable (W : Sub m k) (hs : W.toRepresentation.IsIrreducible)
include hs

theorem line_left (ha : Function.Bijective (one W)) :
    W = locus m .constants := by
  let : (standard m k).IsIrreducible := standard_simple m k
  let : (alt m k).IsIrreducible := one_simple k _
  have hr := ((one W).ofBijective ha).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  have hd : Module.finrank k W.toSubmodule ≠ Module.finrank k (Plane k) := by
    rw [hr,plane_rank]; decide
  have hb : sign W = 0 := by
    rcases IsIrreducible.bijective_or_eq_zero (sign W) with h|h
    · exact ((line_distinct m k).false
        (((one W).ofBijective ha).symm.trans ((sign W).ofBijective h))).elim
    exact h
  apply eq_of_inclusion ((LineB.Corner.irreducible_iff W).mp hs).1 (locus_simple m _)
  intro x hx
  let y : W.toSubmodule := ⟨x,hx⟩
  apply (mem_constant m x).mpr
  refine ⟨one W y,?_⟩
  have h := parts W y
  rw [hb,different_rank (left W) hd,different_rank (right W) hd] at h
  exact h

theorem line_right (hb : Function.Bijective (sign W)) :
    W = locus m .alternating := by
  let : (standard m k).IsIrreducible := standard_simple m k
  let : (trivialR k).IsIrreducible := one_simple k _
  have hr := ((sign W).ofBijective hb).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  have hd : Module.finrank k W.toSubmodule ≠ Module.finrank k (Plane k) := by
    rw [hr,plane_rank]; decide
  have ha : one W = 0 := by
    rcases IsIrreducible.bijective_or_eq_zero (one W) with h|h
    · exact ((line_distinct m k).false
        (((one W).ofBijective h).symm.trans ((sign W).ofBijective hb))).elim
    exact h
  apply eq_of_inclusion ((LineB.Corner.irreducible_iff W).mp hs).1 (locus_simple m _)
  intro x hx
  let y : W.toSubmodule := ⟨x,hx⟩
  apply (mem_alternating m x).mpr
  refine ⟨sign W y,?_⟩
  have h := parts W y
  rw [ha,different_rank (left W) hd,different_rank (right W) hd] at h
  exact h

theorem graph_of (e : W.toRepresentation.Equiv (standard m k)) (q : Option k)
    (h : ∀ x, (left W x,right W x) = (graph q (e x)).2) :
    W = locus m (.plane q) := by
  let : (trivialR k).IsIrreducible := one_simple k _
  let : (alt m k).IsIrreducible := one_simple k _
  have hd : Module.finrank k W.toSubmodule ≠ Module.finrank k k := by
    rw [e.toLinearEquiv.finrank_eq,plane_rank,Module.finrank_self]; decide
  apply eq_of_inclusion ((LineB.Corner.irreducible_iff W).mp hs).1 (locus_simple m _)
  intro x hx
  let y : W.toSubmodule := ⟨x,hx⟩
  apply (mem_graph m q x).mpr
  refine ⟨e y,?_⟩
  have he := parts W y
  rw [different_rank (one W) hd,different_rank (sign W) hd,h] at he
  cases q <;> exact he

theorem graph_left [IsAlgClosed k] (hl : Function.Bijective (left W)) :
    ∃ t, W = locus m (.plane (some t)) := by
  let : (standard m k).IsIrreducible := standard_simple m k
  let e := (left W).ofBijective hl
  let f := (right W).comp e.symm.toIntertwiningMap
  obtain ⟨t,ht⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := standard m k)).2 f
  rw [Algebra.algebraMap_eq_smul_one] at ht
  refine ⟨t,graph_of W hs e _ ?_⟩
  intro x
  have h := congrArg (fun T : IntertwiningMap (standard m k) (standard m k) => T (e x)) ht
  change t • e x = right W (e.symm (e x)) at h
  rw [e.symm_apply_apply] at h
  exact Prod.ext rfl h.symm

theorem classify [IsAlgClosed k] : ∃ d : Shape k, W = locus m d := by
  rcases either W hs with ha|hb|hl|hr
  · exact ⟨_,line_left W hs ha⟩
  · exact ⟨_,line_right W hs hb⟩
  · obtain ⟨_,he⟩ := graph_left W hs hl
    exact ⟨_,he⟩
  · let : (standard m k).IsIrreducible := standard_simple m k
    rcases IsIrreducible.bijective_or_eq_zero (left W) with hl|hl
    · obtain ⟨_,he⟩ := graph_left W hs hl
      exact ⟨_,he⟩
    refine ⟨.plane none,graph_of W hs ((right W).ofBijective hr) _ ?_⟩
    intro x
    rw [hl]
    rfl

end Proj
end
end Level23.Artin.CubicFamily.Split
