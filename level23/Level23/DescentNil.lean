module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
Projectors modulo a nil ideal. We work over arbitrary associative unital rings.
The kernel need only be elementwise nilpotent. No uniform exponent or surjectivity
on non-idempotent elements is needed. The simultaneous conjugating element below
works for every summand of a given finite decomposition at once.
-/
@[expose] public section
namespace Level23.LineB.Descent

variable {R S I : Type*} [Ring R] [Ring S] (T : R →+* S)

/-- Realization-zero endomorphisms are nilpotent, possibly with varying exponents. -/
def NilKernel : Prop := ∀ x, T x = 0 → IsNilpotent x

/-- Only cycle representatives for the projectors are required at this step.
The representatives themselves need not be idempotents. -/
def Represents : Prop := ∀ p : S, IsIdempotentElem p → ∃ q, T q = p

theorem represents_of_surjective (hs : Function.Surjective T) : Represents T :=
  fun p _ => hs p

theorem lift_one (hn : NilKernel T) {p : S} (hp : IsIdempotentElem p)
    (hr : ∃ q, T q = p) : ∃ q, IsIdempotentElem q ∧ T q = p :=
  exists_isIdempotentElem_eq_of_ker_isNilpotent T hn p hr hp

theorem detects_zero (hn : NilKernel T) {p : R} (hp : IsIdempotentElem p) :
    T p = 0 ↔ p = 0 :=
  ⟨fun h => hp.eq_zero_of_isNilpotent (hn _ h), fun h => h ▸ map_zero T⟩

theorem detects_one (hn : NilKernel T) {p : R} (hp : IsIdempotentElem p) :
    T p = 1 ↔ p = 1 := by
  rw [← sub_eq_zero, ← map_one T, ← map_sub]
  -- Use the complementary projector in both rings.
  rw [← neg_eq_zero, ← map_neg, neg_sub, detects_zero T hn hp.one_sub, sub_eq_zero, eq_comm]

/-- Endomorphism rings may be noncommutative. The forward implication uses
lifting. The reverse implication uses the absence of nonzero nil idempotents. -/
theorem only_trivial_iff (hn : NilKernel T) (hr : Represents T) :
    (∀ p : R, IsIdempotentElem p → p = 0 ∨ p = 1) ↔
    (∀ p : S, IsIdempotentElem p → p = 0 ∨ p = 1) := by
  constructor
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := lift_one T hn hp (hr p hp)
    rw [detects_zero T hn hq, detects_one T hn hq]
    exact h q hq
  · intro h p hp
    rw [← detects_zero T hn hp, ← detects_one T hn hp]
    exact h _ (hp.map T)

variable [Fintype I]

/-- Simultaneous conjugation by an element of 1 + ker T. The direction is
chosen so that the resulting element acts from the first system to the second. -/
theorem conjugate_system (hn : NilKernel T) {a b : I → R}
    (ha : CompleteOrthogonalIdempotents a) (hb : CompleteOrthogonalIdempotents b)
    (he : ∀ i, T (a i) = T (b i)) :
    ∃ u : Rˣ, T u = 1 ∧ ∀ i, (u : R) * a i = b i * (u : R) := by
  classical
  let v := ∑ i, b i * a i
  have hv : T v = 1 := by
    calc
      T v = ∑ i, T (b i * a i) := map_sum _ _ _
      _ = ∑ i, T (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, he i, ← map_mul, (hb.idem i).eq]
      _ = 1 := by rw [← map_sum, hb.complete, map_one]
  have hu : IsUnit v := by
    have hz : T (1 - v) = 0 := by rw [map_sub,map_one,hv,sub_self]
    simpa only [sub_sub_cancel] using (hn _ hz).isUnit_one_sub
  refine ⟨hu.unit, hv, fun i => ?_⟩
  change v * a i = b i * v
  simp [v, Finset.sum_mul, Finset.mul_sum, mul_assoc, ha.toOrthogonalIdempotents.mul_eq,
    ← mul_assoc (b i) (b _), hb.toOrthogonalIdempotents.mul_eq, mul_ite, ite_mul]

/-- Lift an ordered decomposition and identify the entire fiber up to
conjugation. In particular if a summand is zero downstairs it is zero upstairs. -/
theorem lift_system (hn : NilKernel T) {p : I → S}
    (hp : CompleteOrthogonalIdempotents p) (hr : ∀ i, ∃ q, T q = p i) :
    ∃ a : I → R, CompleteOrthogonalIdempotents a ∧ (∀ i, T (a i) = p i) ∧
      (∀ i, a i = 0 ↔ p i = 0) ∧
      ∀ b : I → R, CompleteOrthogonalIdempotents b → (∀ i, T (b i) = p i) →
        ∃ u : Rˣ, T u = 1 ∧ ∀ i, (u : R) * a i = b i * (u : R) := by
  obtain ⟨a,ha,he⟩ := hp.lift_of_isNilpotent_ker T hn hr
  have hm : ∀ i, T (a i) = p i := congrFun he
  refine ⟨a,ha,hm,fun i => ?_,fun b hb hm' => ?_⟩
  · rw [← hm i, detects_zero T hn (ha.idem i)]
  · exact conjugate_system T hn ha hb (fun i => (hm i).trans (hm' i).symm)

end Level23.LineB.Descent
