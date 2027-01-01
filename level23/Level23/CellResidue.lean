module
public import Level23.SplZetaLocal

/-! Rational points of the integral model of a number field. Each field-valued
point factors uniquely through its residue field, even at ramified primes. -/
@[expose] public section
open NumberField Ideal
open scoped Classical
namespace Level23.Cell
noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] (A K : Type) [Field A] [Field K]

def primeEquiv [Algebra (ZMod p) A] [Algebra (ZMod p) K] :
    (A →+* K) ≃ (A →ₐ[ZMod p] K) where
  toFun f := ⟨f,fun x => DFunLike.congr_fun
    (Subsingleton.elim (f.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) K)) x⟩
  invFun f := f.toRingHom
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_maps [Finite A] [Finite K] [CharP A p] [CharP K p] {f k : ℕ}
    (ha : Nat.card A = p^f) (hk : Nat.card K = p^k) :
    Nat.card (A →+* K) = if f ∣ k then f else 0 := by
  let : Algebra (ZMod p) A := ZMod.algebra _ _
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  have rank (U : Type) [Field U] [Finite U] [Algebra (ZMod p) U] {n : ℕ}
      (h : Nat.card U = p^n) : Module.finrank (ZMod p) U = n := by
    apply Nat.pow_right_injective hp.out.two_le
    dsimp only
    rw [← h,Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  rw [Nat.card_congr (primeEquiv p A K),← rank A ha,← rank K hk]
  split
  · exact FiniteField.natCard_algHom_of_finrank_dvd ‹_›
  · have : IsEmpty (A →ₐ[ZMod p] K) := not_nonempty_iff.mp
      (mt FiniteField.nonempty_algHom_iff_finrank_dvd.mp ‹_›)
    simp

variable (B : Type) [Field B] [NumberField B] [CharP K p]

def kernelPrime (φ : 𝓞 B →+* K) : ↥(IdealSieve.above B p) := by
  refine ⟨RingHom.ker φ,IdealSieve.mem_above.mpr ⟨RingHom.ker_isPrime _,⟨?_⟩⟩⟩
  ext n
  rw [mem_span_singleton]
  change _ ↔ φ (algebraMap ℤ (𝓞 B) n) = 0
  rw [algebraMap_int_eq, Int.coe_castRingHom, map_intCast,CharP.intCast_eq_zero_iff K p]

theorem residue_max (I : ↥(IdealSieve.above B p)) : I.val.IsMaximal := by
  have := Int.ideal_span_isMaximal_of_prime p
  exact Ideal.primesOver.isMaximal (p := Ideal.span {(p : ℤ)})
    ⟨I.val, IdealSieve.mem_above.mp I.property⟩

attribute [local instance] Ideal.Quotient.field

def atPrime (I : ↥(IdealSieve.above B p)) :
    {φ : 𝓞 B →+* K // kernelPrime p K B φ = I} ≃ ((𝓞 B ⧸ I.val) →+* K) where
  toFun φ := Ideal.Quotient.lift I.val φ.val (by
    intro x hx
    change x ∈ RingHom.ker φ.val
    change x ∈ (kernelPrime p K B φ.val).val
    rwa [φ.property])
  invFun u := ⟨u.comp (Ideal.Quotient.mk I.val),by
    have := residue_max p B I
    apply Subtype.ext
    ext x
    change u ((Ideal.Quotient.mk I.val) x) = 0 ↔ x ∈ I.val
    rw [map_eq_zero_iff u u.injective,Ideal.Quotient.eq_zero_iff_mem]⟩
  left_inv φ := by
    apply Subtype.ext
    ext x
    rfl
  right_inv u := by
    apply Ideal.Quotient.ringHom_ext
    ext x
    rfl

def pointsEquiv : (𝓞 B →+* K) ≃
    (Σ I : ↥(IdealSieve.above B p), ((𝓞 B ⧸ I.val) →+* K)) :=
  (Equiv.sigmaFiberEquiv (kernelPrime p K B)).symm.trans (Equiv.sigmaCongrRight (atPrime p K B))

theorem residueFinite (I : ↥(IdealSieve.above B p)) : Finite (𝓞 B ⧸ I.val) := by
  have := residue_max p B I
  exact Ring.HasFiniteQuotients.finiteQuotient (Ideal.IsMaximal.ne_bot_of_isIntegral_int I.val)

theorem residueChar (I : ↥(IdealSieve.above B p)) : CharP (𝓞 B ⧸ I.val) p := by
  have := residue_max p B I
  obtain ⟨_,h⟩ := IdealSieve.mem_above.mp I.property
  have hmem : (p : ℤ) ∈ I.val.under ℤ := h.over ▸ Ideal.subset_span (by simp)
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  change algebraMap ℤ (𝓞 B) (p : ℤ) ∈ I.val at hmem
  simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hmem

variable [Finite K]

omit [CharP K p] in
theorem finite_residue_maps (I : ↥(IdealSieve.above B p)) :
    Finite (𝓞 B ⧸ I.val →+* K) := by
  have := residueFinite p B I
  exact Finite.of_injective (fun φ => (φ : 𝓞 B ⧸ I.val → K)) DFunLike.coe_injective

include p hp in
theorem finite_points : Finite (𝓞 B →+* K) := by
  have := finite_residue_maps p K B
  exact Finite.of_equiv _ (pointsEquiv p K B).symm

theorem count_points {k : ℕ} (hk : Nat.card K = p^k) :
    Nat.card (𝓞 B →+* K) = ∑ I : ↥(IdealSieve.above B p),
      if I.val.inertiaDeg ℤ ∣ k then I.val.inertiaDeg ℤ else 0 := by
  have := finite_residue_maps p K B
  rw [Nat.card_congr (pointsEquiv p K B),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro I _
  have := residue_max p B I
  have := residueFinite p B I
  have := residueChar p B I
  exact finite_maps p _ K (IdealSieve.data_of_mem I.property).2.2 hk

end
end Level23.Cell
