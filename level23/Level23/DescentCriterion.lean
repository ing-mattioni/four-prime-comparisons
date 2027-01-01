module

public import Level23.DescentScalar
public import Level23.DescentSummands
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Projector descent, combining the two reductions. Only a model of the
equivariance equations over the smaller algebraically closed field is
required. Nilpotence and algebraicity of the small-field projectors are
separate arithmetic hypotheses. The latter is not inferred from simplicity.
-/
@[expose] public section
open CategoryTheory CategoryTheory.Limits Representation
namespace Level23.LineB.Descent

variable {k K n I G H C : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype n] [DecidableEq n] [Category* C] [Preadditive C] {X : C}
  (D : H → Matrix n n k) (T : End X →+* Matrix n n k)

/-- All equivariant projectors **over k** have cycle representatives.
We impose no requirement on arbitrary elements of the commutant. -/
def CycleClasses : Prop :=
  ∀ p : Matrix n n k, IsIdempotentElem p → (∀ g, Commute p (D g)) → ∃ q, T q = p

theorem descend_decomposition [IsAlgClosed k] [IsIdempotentComplete C] [Fintype I]
    (hn : NilKernel T) (hc : CycleClasses D T)
    (p : I → Matrix n n K) (hp : CompleteOrthogonalIdempotents p)
    (he : ∀ i, Equivariant K D (p i)) :
    ∃ (Y : I → C) (i : ∀ t, Y t ⟶ X) (r : ∀ t, X ⟶ Y t)
        (b : Bicone Y) (u : Matrix n n K), b.pt = X ∧ Nonempty b.IsBilimit ∧
        (∀ t, i t ≫ r t = 𝟙 _) ∧ CompleteOrthogonalIdempotents (fun t => End.of (r t ≫ i t)) ∧
        IsUnit u ∧ Equivariant K D u ∧
        (∀ t, u * p t = (algebraMap k K).mapMatrix (T (.of (r t ≫ i t))) * u) ∧
        (∀ t, IsZero (Y t) ↔ p t = 0) := by
  obtain ⟨q,u,hq,heq,hu,heu,hv⟩ := system_over_base D p hp he
  obtain ⟨Y,i,r,b,hb,hb',hi,hm,ho,hz⟩ := descend_summands T hn q hq
    (fun t => hc _ (hq.idem t) (heq t))
  refine ⟨Y,i,r,b,u,hb,hb',hi,ho,hu,heu,fun t => ?_,fun t => ?_⟩
  · rw [hm,hv]
  rw [hz]
  let J : Matrix n n k →+* Matrix n n K := (algebraMap k K).mapMatrix
  have inj : Function.Injective J := Matrix.map_injective (algebraMap k K).injective
  constructor
  · intro h
    apply hu.mul_left_cancel
    rw [hv,h,map_zero,zero_mul,mul_zero]
  · intro h
    apply inj
    apply hu.mul_right_cancel
    change (algebraMap k K).mapMatrix (q t) * u = J 0 * u
    rw [← hv,h,mul_zero,map_zero,zero_mul]

variable [Monoid G] {V : Type*} [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (E : Module.End K V ≃ₐ[K] Matrix n n K)

/-- The small-field constraints define precisely the equivariant endomorphisms
of the given representation. For an action itself defined over k, one may
take the matrices of the action as the constraints. -/
def ModelsCommutant : Prop :=
  ∀ f : Module.End K V, Equivariant K D (E f) ↔ (∀ g, Commute f (ρ g))

theorem model_of_action (A : G → Matrix n n k)
    (h : ∀ g, E (ρ g) = (algebraMap k K).mapMatrix (A g)) :
    ModelsCommutant A ρ E := by
  intro f
  constructor
  · intro h' g
    apply E.injective
    rw [map_mul,map_mul,h]
    exact h' g
  · intro h' g
    rw [← h]
    exact (h' g).map E

theorem image_trivial [IsAlgClosed k]
    (hn : NilKernel T) (hc : CycleClasses D T)
    (hs : ∀ q : End X, IsIdempotentElem q → q = 0 ∨ q = 1)
    (hm : ModelsCommutant D ρ E) (p : IntertwiningMap ρ ρ) (hp : IsIdempotentElem p) :
    p = 0 ∨ p = 1 := by
  have hbase : ∀ q : Matrix n n k, IsIdempotentElem q → (∀ g, Commute q (D g)) →
      q = 0 ∨ q = 1 := by
    intro q hq he
    obtain ⟨a,ha,rfl⟩ := lift_one T hn hq (hc q hq he)
    exact (hs a ha).imp (detects_zero T hn ha).mpr (detects_one T hn ha).mpr
  have hl : IsIdempotentElem p.toLinearMap :=
    congrArg IntertwiningMap.toLinearMap hp.eq
  have he : Equivariant K D (E p.toLinearMap) := (hm _).mpr p.isIntertwining'
  rcases (only_trivial_base_change (K := K) D).mp hbase _ (hl.map E) he with h|h
  · exact .inl (IntertwiningMap.ext (E.injective (h.trans (map_zero E).symm)))
  · exact .inr (IntertwiningMap.ext (E.injective (h.trans (map_one E).symm)))

/-- Every realization-side projector descends when the source has only trivial
projectors. The argument does not require semisimplicity. -/
theorem projector_descent [IsAlgClosed k]
    (hn : NilKernel T) (hc : CycleClasses D T)
    (hs : ∀ q : End X, IsIdempotentElem q → q = 0 ∨ q = 1)
    (hm : ModelsCommutant D ρ E) (real : (X ⟶ X) → IntertwiningMap ρ ρ)
    (r₀ : real 0 = 0) (r₁ : real (𝟙 X) = 1)
    (p : IntertwiningMap ρ ρ) (hp : IsIdempotentElem p) :
    ∃ q : X ⟶ X, q ≫ q = q ∧ real q = p := by
  rcases image_trivial D T ρ E hn hc hs hm p hp with h|h
  · exact ⟨0,zero_comp,r₀.trans h.symm⟩
  · exact ⟨𝟙 X,Category.id_comp _,r₁.trans h.symm⟩

theorem irreducible_of_trivial [IsAlgClosed k] [Nontrivial V] [ρ.IsSemisimpleRepresentation]
    (hn : NilKernel T) (hc : CycleClasses D T)
    (hs : ∀ q : End X, IsIdempotentElem q → q = 0 ∨ q = 1)
    (hm : ModelsCommutant D ρ E) : ρ.IsIrreducible := by
  apply irreducible_of_scalar_projectors ρ
  intro p hp
  rcases image_trivial D T ρ E hn hc hs hm p hp with h|h
  · exact ⟨0, (zero_smul _ _).trans h.symm⟩
  · exact ⟨1, (one_smul _ _).trans h.symm⟩

/-- The converse direction only uses nilpotence and compatibility of the
realization. No fullness, algebraic closure, or semisimplicity is needed. -/
theorem trivial_of_irreducible [ρ.IsIrreducible]
    (hn : NilKernel T) (ht : ∀ q g, Commute (T q) (D g))
    (hm : ModelsCommutant D ρ E) (q : End X) (hq : IsIdempotentElem q) :
    q = 0 ∨ q = 1 := by
  let J : Matrix n n k →+* Matrix n n K := (algebraMap k K).mapMatrix
  have inj : Function.Injective J := Matrix.map_injective (algebraMap k K).injective
  let a := E.symm (J (T q))
  have ha : IsIdempotentElem a := ((hq.map T).map J).map E.symm
  have he : Equivariant K D (E a) := by
    rw [show E a = J (T q) from E.apply_symm_apply _]
    exact fun g => (ht q g).map J
  let p : IntertwiningMap ρ ρ := ⟨a, (hm a).mp he⟩
  rw [← detects_zero T hn hq, ← detects_one T hn hq]
  rcases IsIrreducible.injective_or_eq_zero p with h|h
  · have h₁ : a = 1 := by
      apply LinearMap.ext
      intro v
      apply h
      exact LinearMap.congr_fun ha.eq v
    exact .inr (inj (E.symm.injective (h₁.trans (by rw [map_one,map_one]))))
  · have h₀ : a = 0 := congrArg IntertwiningMap.toLinearMap h
    exact .inl (inj (E.symm.injective (h₀.trans (by rw [map_zero,map_zero]))))

/-- In a pseudoabelian category with binary biproducts, the relevant source
condition is indecomposability, which is weaker than simplicity. -/
theorem indecomposable_iff_irreducible [HasBinaryBiproducts C] [IsIdempotentComplete C]
    [IsAlgClosed k] [Nontrivial V] [ρ.IsSemisimpleRepresentation]
    (hn : NilKernel T) (hc : CycleClasses D T) (ht : ∀ q g, Commute (T q) (D g))
    (hm : ModelsCommutant D ρ E) : Indecomposable X ↔ ρ.IsIrreducible := by
  constructor
  · intro h
    exact irreducible_of_trivial D T ρ E hn hc (trivial_of_indecomposable h) hm
  · intro h
    refine indecomposable_of_trivial ?_ (trivial_of_irreducible D T ρ E hn ht hm)
    intro hx
    have hz : (1 : End X) = 0 := End.ext ((IsZero.iff_id_eq_zero _).mp hx)
    have one : (1 : Matrix n n k) = 0 := by rw [← map_one T,hz,map_zero]
    have he : (1 : Module.End K V) = 0 := by
      apply E.injective
      rw [map_one,map_zero,← map_one ((algebraMap k K).mapMatrix : Matrix n n k →+* _),
        one,map_zero]
    exact one_ne_zero he

end Level23.LineB.Descent
