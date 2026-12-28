import Isolated.Upgrade
import Isolated.Integral
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card

/-!
# Finite support from a single coefficient

A diagonal match confines the trace to the roots of a fixed monic
polynomial. Opposite roots give the same square, and only zero is fixed
by negation. The exceptional paired traces contribute at most two
additional squares, the roots of the same quadratic in both orientations.
-/
noncomputable section
namespace Isolated
open Filter Polynomial

private theorem real_zeros (s : Set ℝ) (f : ℤ[X]) (hf : f.Monic)
    (h : ∀ t ∈ s, aeval (t:ℂ) f = 0) : s.Finite ∧ s.ncard ≤ f.natDegree := by
  classical
  have hi : Function.Injective Complex.ofReal := Complex.ofReal_injective
  have hsub : Complex.ofReal '' s ⊆ f.rootSet ℂ := by
    rintro _ ⟨t,ht,rfl⟩
    exact mem_rootSet'.mpr ⟨(hf.map _).ne_zero,h t ht⟩
  have hfin := f.rootSet_finite ℂ
  refine ⟨(hfin.subset hsub).of_finite_image hi.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective s hi]
  refine (Set.ncard_le_ncard hsub hfin).trans ?_
  rw [rootSet_def, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

private theorem bound_squares (A : Set ℝ) (ha : A.Finite) (hs : ∀ a ∈ A, -a ∈ A) :
    ((fun a : ℝ => a^2) '' A).ncard ≤ (A.ncard+1)/2 := by
  let P := {a ∈ A | 0 ≤ a}
  let N := (fun a : ℝ => -a) '' P
  have hp : P.Finite := ha.subset (fun _ h => h.1)
  have hn : N.Finite := hp.image _
  have hneg : N.ncard = P.ncard :=
    Set.ncard_image_of_injective P (fun _ _ h => neg_injective h)
  have hu : P ∪ N ⊆ A := by
    rintro a (h | ⟨b,hb,rfl⟩)
    · exact h.1
    · exact hs b hb.1
  have hi : P ∩ N ⊆ ({0} : Set ℝ) := by
    rintro _ ⟨h, b, hb, rfl⟩
    exact Set.mem_singleton_iff.mpr (le_antisymm (neg_nonpos.mpr hb.2) h.2)
  have hu' := Set.ncard_le_ncard hu ha
  have hi' := Set.ncard_le_ncard hi (Set.finite_singleton 0)
  rw [Set.ncard_singleton] at hi'
  have hsum := Set.ncard_union_add_ncard_inter P N hp hn
  have hsq : (fun a : ℝ => a^2) '' A ⊆ (fun a : ℝ => a^2) '' P := by
    rintro _ ⟨a,h,rfl⟩
    rcases le_total 0 a with h'|h'
    · exact ⟨a,⟨h,h'⟩,rfl⟩
    · exact ⟨-a,⟨hs a h,neg_nonneg.mpr h'⟩,neg_sq a⟩
  exact (Set.ncard_le_ncard hsq (hp.image _)).trans
    ((Set.ncard_image_le hp).trans (by omega))

private def pairPoly : ℤ[X] := X^2 - (3*X-1)

private theorem pairPoly_monic : pairPoly.Monic := by
  have hd : (3*X-1 : ℤ[X]).natDegree ≤ 1 := by compute_degree!
  exact (monic_X_pow 2).sub_of_left (degree_lt_degree (by rw [natDegree_X_pow]; omega))

private theorem pairPoly_root (t : ℝ) (ht : t^2 = 3*t-1) : aeval (t:ℂ) pairPoly = 0 := by
  have ht' : (t:ℂ)^2 = 3*(t:ℂ)-1 := by exact_mod_cast ht
  simp [pairPoly,map_ofNat,ht']

private theorem paired_square {a b : ℝ} (h : paired a b) : (a^2)^2 = 3*a^2-1 := by
  have h' : a^2*b^2 = 1 := by rw [← mul_pow,h.1]; norm_num
  linear_combination a^2*h.2 - h'

/-- A common finite set of squared traces, of size at most ⌈m/2⌉ + 2, outside
one finite exceptional set of places. -/
theorem finite_support {V : Type*} {x z : V → ℝ} {m : ℕ} (hm : 5 ≤ m)
    (ha : aligned x z) (h : linearMatch x z m) :
    ∃ S : Set ℝ, S.Finite ∧ S.ncard ≤ (m+1)/2+2 ∧
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ 4 ∧ IsIntegral ℤ (t:ℂ)) ∧
      ∀ᶠ u in cofinite, (x u)^2 ∈ S ∧ (z u)^2 ∈ S := by
  let A := {a : ℝ | hit a m}
  let B := {t : ℝ | t^2 = 3*t-1}
  obtain ⟨f,hf,hd,hz⟩ := match_fixed_monic m hm
  obtain ⟨ha',hca⟩ := real_zeros A f hf hz
  obtain ⟨hb,hcb⟩ := real_zeros B pairPoly pairPoly_monic pairPoly_root
  have hd' : pairPoly.natDegree ≤ 2 := by unfold pairPoly; compute_degree!
  refine ⟨(fun a : ℝ => a^2) '' A ∪ B, (ha'.image _).union hb, ?_, ?_, ?_⟩
  · have hs := bound_squares A ha' (fun a he => (hit_sign a m).mpr he)
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hs.trans (by omega)) (hcb.trans hd'))
  · rintro t (⟨a,ha'',rfl⟩ | ht)
    · exact ⟨sq_nonneg _,one_trace_tempered m hm a ha'',integral_match m hm a ha''⟩
    · change t^2 = 3*t-1 at ht
      exact ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg (t-3)],
        ⟨pairPoly,pairPoly_monic,pairPoly_root t ht⟩⟩
  · filter_upwards [ha,h] with u hu he
    rcases hu with hu|hu
    · rw [← hu,on_diagonal] at he
      rw [← hu]
      exact ⟨Or.inl ⟨x u,he,rfl⟩,Or.inl ⟨x u,he,rfl⟩⟩
    · have hswap : paired (z u) (x u) := ⟨(mul_comm _ _).trans hu.1,(add_comm _ _).trans hu.2⟩
      exact ⟨Or.inr (paired_square hu),Or.inr (paired_square hswap)⟩

end Isolated
