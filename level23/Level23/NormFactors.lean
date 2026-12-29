module
public import Mathlib

@[expose] public section

/-!
# Kummer–Dedekind and the local norm polynomial

A prime ideal above p contributes one factor regardless of ramification.
Accordingly, the product on the polynomial side uses distinct irreducible
factors of the reduction, each with exponent given by its degree.
-/

open NumberField Polynomial
namespace Level23

theorem norm_factors {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    (∏ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
      (1 - X ^ P.inertiaDeg ℤ : ℤ[X])) =
    ∏ Q ∈ RingOfIntegers.monicFactorsMod θ p, (1 - X ^ Q.natDegree : ℤ[X]) := by
  have := Int.ideal_span_isMaximal_of_prime p
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [NeZero.ne p]
  let e : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ≃
      IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K) :=
    Equiv.subtypeEquivRight fun _ ↦
      (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)).symm
  rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort (RingOfIntegers.monicFactorsMod θ p)]
  symm
  apply Fintype.prod_equiv ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm.trans e)
  intro Q
  exact congrArg (fun d : ℕ ↦ (1 - X ^ d : ℤ[X]))
    (NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp Q.2).symm

end Level23
