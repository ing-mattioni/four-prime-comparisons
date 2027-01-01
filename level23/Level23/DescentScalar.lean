module

public import Level23.DescentNil
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Scalar descent of equivariant decompositions. Given any family of matrices
defined over an algebraically closed field k, an equivariant direct sum
decomposition over a field extension K is defined over k up to a single
equivariant change of basis over K. Central equivariant projectors descend
literally. The extension K/k may be transcendental. The index set of matrices
imposing equivariance may be infinite.
-/
@[expose] public section
open Matrix
namespace Level23.LineB.Descent

variable {k K n I G : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype n] [DecidableEq n]

theorem specialize (k A : Type*) [Field k] [IsAlgClosed k]
    [CommRing A] [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] :
    Nonempty (A →ₐ[k] k) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)⟩

omit [Algebra k K] in
/-- If a square matrix specializes to the identity at some point then it
is invertible over any field in which its coefficient ring embeds. -/
theorem det_specialize {A : Type*} [CommRing A]
    (j : A →+* K) (hj : Function.Injective j) (s : A →+* k)
    (x : Matrix n n A) (hx : s.mapMatrix x = 1) : IsUnit (j.mapMatrix x) := by
  rw [isUnit_iff_isUnit_det, ← j.map_det, isUnit_iff_ne_zero, ← map_zero j, hj.ne_iff]
  intro hz
  have h := s.map_det x
  rw [hz, hx, map_zero,det_one] at h
  exact zero_ne_one h

variable (K) (D : G → Matrix n n k)

/-- Equivariance for a collection of operators after extension of scalars. -/
def Equivariant (p : Matrix n n K) : Prop :=
  ∀ g, Commute p ((algebraMap k K).mapMatrix (D g))

variable {K} [Fintype I]

/-- Simultaneous descent. A single invertible intertwiner identifies every
projector with its corresponding projector defined over k. -/
theorem system_over_base [IsAlgClosed k] (p : I → Matrix n n K)
    (hp : CompleteOrthogonalIdempotents p) (he : ∀ i, Equivariant K D (p i)) :
    ∃ (q : I → Matrix n n k) (u : Matrix n n K),
      CompleteOrthogonalIdempotents q ∧ (∀ i g, Commute (q i) (D g)) ∧
      IsUnit u ∧ Equivariant K D u ∧
      ∀ i, u * p i = (algebraMap k K).mapMatrix (q i) * u := by
  classical
  let a : I × n × n → K := fun t => p t.1 t.2.1 t.2.2
  let A := Algebra.adjoin k (Set.range a)
  have : Algebra.FiniteType k A := .adjoin_of_finite (Set.finite_range a)
  obtain ⟨s⟩ := specialize k A
  let j := A.val.toRingHom
  have hj : Function.Injective j := fun _ _ h => Subtype.ext h
  let J : Matrix n n A →+* Matrix n n K := j.mapMatrix
  let S : Matrix n n A →+* Matrix n n k := s.toRingHom.mapMatrix
  let B : Matrix n n k →+* Matrix n n A := (algebraMap k A).mapMatrix
  have inj : Function.Injective J := Matrix.map_injective hj
  have jb (x : Matrix n n k) : J (B x) = (algebraMap k K).mapMatrix x := rfl
  have sb (x : Matrix n n k) : S (B x) = x := Matrix.ext fun i l => s.commutes (x i l)
  let r : I → Matrix n n A := fun i =>
    Matrix.of fun b c => ⟨p i b c, Algebra.subset_adjoin ⟨(i,b,c),rfl⟩⟩
  have jr : J ∘ r = p := rfl
  have hr : CompleteOrthogonalIdempotents r :=
    (CompleteOrthogonalIdempotents.map_injective_iff J inj).mp (jr.symm ▸ hp)
  let q := S ∘ r
  have hq : CompleteOrthogonalIdempotents q := hr.map S
  have eqv (i : I) (g : G) : Commute (q i) (D g) := by
    have hc : Commute (r i) (B (D g)) := by
      apply inj
      rw [map_mul,map_mul,jb]
      exact he i g
    have h := hc.map S
    rw [sb] at h
    exact h
  let v := ∑ i, B (q i) * r i
  have sv : S v = 1 := by
    calc
      S v = ∑ i, S (B (q i) * r i) := map_sum _ _ _
      _ = ∑ i, q i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, sb]
        exact (hq.idem i).eq
      _ = 1 := hq.complete
  refine ⟨q,J v,hq,eqv,det_specialize j hj s.toRingHom v sv,?_,?_⟩
  · intro g
    unfold v
    rw [map_sum]
    apply Commute.sum_left
    intro i _
    rw [map_mul,jb]
    exact ((eqv i g).map (algebraMap k K).mapMatrix).mul_left (he i g)
  · intro i
    have ha : CompleteOrthogonalIdempotents (B ∘ q) := hq.map B
    have hv : v * r i = B (q i) * v := by
      change (∑ l, (B ∘ q) l * r l) * r i = (B ∘ q) i * (∑ l, (B ∘ q) l * r l)
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc,
        hr.toOrthogonalIdempotents.mul_eq, ← mul_assoc ((B ∘ q) i) ((B ∘ q) _),
        ha.toOrthogonalIdempotents.mul_eq, mul_ite, ite_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hm := congrArg J hv
    rw [map_mul,map_mul,jb] at hm
    exact hm

/-- For an individual summand, descend the decomposition into image and kernel. -/
theorem projector_over_base [IsAlgClosed k] (p : Matrix n n K)
    (hp : IsIdempotentElem p) (he : Equivariant K D p) :
    ∃ (q : Matrix n n k) (u : Matrix n n K),
      IsIdempotentElem q ∧ (∀ g, Commute q (D g)) ∧
      IsUnit u ∧ Equivariant K D u ∧
      u * p = (algebraMap k K).mapMatrix q * u := by
  let ps := ![p, 1 - p]
  have hs : CompleteOrthogonalIdempotents ps :=
    CompleteOrthogonalIdempotents.pair_iff'ₛ.mpr (by simp [mul_sub,sub_mul,hp.eq])
  have he' : ∀ i, Equivariant K D (ps i) := by
    refine Fin.forall_fin_two.mpr ⟨he, fun g => ?_⟩
    exact (Commute.one_left _).sub_left (he g)
  obtain ⟨q,u,hq,hc,hu,hu',hv⟩ := system_over_base D ps hs he'
  exact ⟨q 0,u,hq.idem _,hc _,hu,hu',hv 0⟩

/-- For a projector central in the equivariant endomorphism ring, the
intertwiner disappears and the lift is unique. This is automatic for every
projector when the equivariant endomorphism ring is commutative. -/
theorem central_projector [IsAlgClosed k] (p : Matrix n n K)
    (hp : IsIdempotentElem p) (he : Equivariant K D p)
    (hc : ∀ u, Equivariant K D u → Commute p u) :
    ∃! q : Matrix n n k, IsIdempotentElem q ∧ (∀ g, Commute q (D g)) ∧
      (algebraMap k K).mapMatrix q = p := by
  obtain ⟨q,u,hq,heq,hu,heu,hv⟩ := projector_over_base D p hp he
  have h : (algebraMap k K).mapMatrix q = p := hu.mul_right_cancel
    (hv.symm.trans (hc u heu).symm.eq)
  refine ⟨q,⟨hq,heq,h⟩,fun r hr => ?_⟩
  exact Matrix.map_injective (algebraMap k K).injective (hr.2.2.trans h.symm)

/-- Proper equivariant splittings over K exist exactly when they already
exist over k. This statement does not require semisimplicity. -/
theorem only_trivial_base_change [IsAlgClosed k] :
    (∀ p : Matrix n n k, IsIdempotentElem p → (∀ g, Commute p (D g)) → p = 0 ∨ p = 1) ↔
    (∀ p : Matrix n n K, IsIdempotentElem p → Equivariant K D p → p = 0 ∨ p = 1) := by
  let j : Matrix n n k →+* Matrix n n K := (algebraMap k K).mapMatrix
  have inj : Function.Injective j := Matrix.map_injective (algebraMap k K).injective
  constructor
  · intro h p hp he
    obtain ⟨q,u,hq,heq,hu,_,hv⟩ := projector_over_base D p hp he
    rcases h q hq heq with h0|h1
    · left
      apply hu.mul_left_cancel
      rwa [h0,map_zero,zero_mul,← mul_zero u] at hv
    · right
      apply hu.mul_left_cancel
      rw [h1,map_one,one_mul] at hv
      rwa [mul_one]
  · intro h p hp he
    rcases h (j p) (hp.map j) (fun g => (he g).map j) with h0|h1
    · exact .inl (inj (h0.trans (map_zero j).symm))
    · exact .inr (inj (h1.trans (map_one j).symm))

end Level23.LineB.Descent
