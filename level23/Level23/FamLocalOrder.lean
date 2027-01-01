module
public import Level23.FamLocalMain
public import Level23.IdelicCharacter

/-! The inducing class character has exact order three, already detected
at 2. Frobenius values determine the character on all ideal classes. -/
@[expose] public section
open NumberField Ideal Polynomial
open scoped Classical nonZeroDivisors
namespace Level23.Artin.CubicFamily
noncomputable section

theorem two_family (m : Parameter) : ¬ 2 ∣ (Δ m).natAbs ∧ rootsMod m 2 = 0 := by
  obtain ⟨k,hk⟩ := m.property
  constructor
  · intro hn
    rw [← Int.natCast_dvd, Δ, hk] at hn
    push_cast at hn
    obtain ⟨x,hx⟩ := hn
    have h : 2 * (x + 54 * (k : ℤ)^2 + 54*k + 12) = 1 := by linear_combination -hx
    omega
  · have h : (m.val : ZMod 2) = 1 := by
      rw [hk]
      push_cast
      rw [show (2 : ZMod 2) = 0 by decide]
      ring
    rw [rootsMod,h]
    decide

theorem euler_two (m : Parameter) {a D : ℤ} (he : a ^ 2 * D = Δ m) :
    explicitEuler m D 2 = 1 + X + X^2 := by
  have hn := (two_family m).1
  have hd : ¬ 2 ∣ D.natAbs := by
    intro h
    apply hn
    rw [← he,Int.natAbs_mul]
    exact dvd_mul_of_dvd_right h _
  simp [explicitEuler,hd,hn,rootEuler,(two_family m).2]

namespace FrobValues
variable {m : Parameter} {ψ : (E m).fixingSubgroup →* ℂ}
    {c c' : ClassGroup (𝓞 (E m)) →* ℂ}

theorem pow (hc : FrobValues m ψ c) (k : ℕ) : FrobValues m (ψ^k) (c^k) := by
  intro U Q hQ hq σ hσ
  have h := hc U Q hQ hq σ hσ
  rw [classValue_place] at h ⊢
  rw [MonoidHom.pow_apply, MonoidHom.pow_apply,h]

theorem square (hc : FrobValues m ψ c) : FrobValues m (ψ^2) (c^2) := hc.pow 2

theorem unique (hc : FrobValues m ψ c) (hc' : FrobValues m ψ c') : c = c' := by
  have hv (I : Ideal (𝓞 (E m))) : classValue c I = classValue c' I := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => rw [classValue_zero,classValue_zero]
    | h₂ I h =>
      rw [Ideal.isUnit_iff,← Ideal.one_eq_top] at h
      rw [h,classValue_one,classValue_one]
    | h₃ I P _ hP ih =>
      rw [classValue_mul,classValue_mul,ih]
      let U : Idelic.Place (E m) := ⟨P,Ideal.isPrime_of_prime hP,hP.ne_zero⟩
      have : U.asIdeal.IsPrime := U.isPrime
      obtain ⟨⟨Q,hQ,hq⟩⟩ := U.asIdeal.nonempty_primesOver (S := 𝓞 (L m))
      have hn := Ideal.ne_bot_of_liesOver_of_ne_bot U.ne_bot Q
      have : Finite ((𝓞 (L m)) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hn
      obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 (E m)) Gal(L m/E m) Q
      exact congrArg (· * classValue c' I)
        ((hc U Q (hQ.isMaximal hn) hq σ hσ).trans (hc' U Q (hQ.isMaximal hn) hq σ hσ).symm)
  ext a
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective a
  rw [← classValue_mk, ← classValue_mk,hv]

theorem nontrivial (hc : FrobValues m ψ c) (hψ : orderOf ψ = 3) : c ≠ 1 := by
  intro h
  obtain ⟨a,D,he,hs,_⟩ := conductor_all m
  have hp := class_euler_explicit m he hs hψ hc 2
  rw [euler_two m he,h] at hp
  have hz := congrArg (Polynomial.eval (1 : ℂ)) hp
  rw [Polynomial.eval_prod] at hz
  have hne : (IdealSieve.above (E m) 2).Nonempty := by
    by_contra hn
    have hh := degree_two_sum (quadratic m) 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hh
    contradiction
  obtain ⟨I,hi⟩ := hne
  have hI : I ≠ 0 := (IdealSieve.data_of_mem hi).1.ne_zero
  have hzero : (1 - C (classValue (1 : ClassGroup (𝓞 (E m)) →* ℂ) I) *
      X ^ I.inertiaDeg ℤ).eval 1 = 0 := by rw [classValue,dite_eq_right hI]; simp
  rw [Finset.prod_eq_zero hi hzero] at hz
  norm_num at hz

theorem order (hc : FrobValues m ψ c) (hψ : orderOf ψ = 3) : orderOf c = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := hc.pow 3
  rw [(orderOf_eq_prime_iff.mp hψ).1] at h
  apply orderOf_eq_prime _ (hc.nontrivial hψ)
  apply h.unique
  intro U Q hQ hq σ hσ
  rw [classValue_place,MonoidHom.one_apply,MonoidHom.one_apply]

theorem idelic_order (hc : FrobValues m ψ c) (hψ : orderOf ψ = 3) :
    orderOf (Idelic.classCharacter (E m) c) = 3 :=
  (Idelic.orderOf_classCharacter _ c).trans (hc.order hψ)

theorem opposite_polynomial (hc : FrobValues m ψ c) (hψ : orderOf ψ = 3)
    {a D : ℤ} (he : a ^ 2 * D = Δ m) (hs : Squarefree D)
    (p : ℕ) [Fact p.Prime] :
    (∏ I ∈ IdealSieve.above (E m) p, (1 - C (classValue (c^2) I) * X ^ I.inertiaDeg ℤ)) =
      (explicitEuler m D p).map (Int.castRingHom ℂ) := by
  have ht : orderOf (ψ ^ 2) = 3 := by
    rw [orderOf_pow' _ (by decide : (2 : ℕ) ≠ 0),hψ]
    decide
  exact class_euler_explicit m he hs ht hc.square p

end FrobValues
end
end Level23.Artin.CubicFamily
