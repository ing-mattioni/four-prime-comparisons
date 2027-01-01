module
public import Level23.Class23Regroup

/-!
Comparison in the complex polynomial ring and the full, ungrouped
Euler product attached to any faithful character of the class group.
-/
@[expose] public section
open NumberField Ideal Polynomial
open scoped nonZeroDivisors Classical
namespace Level23.Artin.CubicInduction
noncomputable section

theorem norm_class_term (ψ : Cl →* ℂ) (U : FinitePlaceD) (s : ℂ) :
    ‖ψ (UClass U) * (U.asIdeal.absNorm : ℂ)^(-s)‖ = (U.asIdeal.absNorm : ℝ)^(-s.re) := by
  have hn := (below U).property.pos.trans_le (below_le_norm U)
  have he : ψ (UClass U)^3 = 1 := by rw [← map_pow, UClass_three, map_one]
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one he (by decide), one_mul,
    Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]

theorem class_product (ψ : Cl →* ℂ) (hin : Function.Injective ψ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun U : FinitePlaceD ↦ (1 - ψ (UClass U) * (U.asIdeal.absNorm : ℂ)^(-s))⁻¹)
      (etaL s) := by
  rw [etaL_eq_series hs]
  exact regroup_D _ (fun U ↦ norm_class_term ψ U s) hs _ (fun p ↦ class_euler ψ hin p s)
    (eta_euler_product hs)

theorem norm_as_prime_power (p : Nat.Primes) (U : FinitePlaceD) (hu : U ∈ above p) :
    U.asIdeal.absNorm = p.val ^ U.asIdeal.inertiaDeg ℤ := by
  have he : (U.asIdeal.under ℤ).absNorm = p.val := congrArg Subtype.val ((mem_above p U).mp hu)
  rw [← he]
  exact (Ideal.absNorm_pow_inertiaDeg (U.asIdeal.under ℤ) U.asIdeal).symm

private theorem eq_on_nat_powers {p : ℕ} (hp : p.Prime) {A B : ℂ[X]}
    (h : ∀ n : ℕ, A.eval ((p : ℂ)^n) = B.eval ((p : ℂ)^n)) : A = B := by
  by_contra hn
  let f : ℕ → ℂ := fun n ↦ (p : ℂ)^n
  have hf : Function.Injective f := by
    intro m n e
    apply Nat.pow_right_injective hp.one_lt
    change (p : ℂ)^m = (p : ℂ)^n at e
    exact_mod_cast e
  apply (Set.infinite_range_of_injective hf)
  refine (A-B).roots.toFinset.finite_toSet.subset ?_
  rintro _ ⟨n,rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hn)]
  change (A-B).eval ((p : ℂ)^n) = 0
  rw [eval_sub, h, sub_self]

theorem class_polynomial (ψ : Cl →* ℂ) (hin : Function.Injective ψ) (p : Nat.Primes) :
    (∏ U ∈ above p, (1 - C (ψ (UClass U)) * X ^ U.asIdeal.inertiaDeg ℤ)) =
      (etaEuler p.val).map (Int.castRingHom ℂ) := by
  apply eq_on_nat_powers p.property
  intro n
  have h := class_euler ψ hin p (-(n : ℂ))
  simp only [neg_neg, Complex.cpow_natCast, primeDenom] at h
  rw [← h, eval_prod]
  refine Finset.prod_congr rfl fun U hU ↦ ?_
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, norm_as_prime_power p U hU, Nat.cast_pow,
    ← pow_mul, ← pow_mul, mul_comm n]

theorem idelic_polynomial {ξ : Idelic.C D →ₜ* ℂ} (hξ : Idelic.Unramified D ξ) (hne : ξ ≠ 1)
    (p : Nat.Primes) :
    (∏ U ∈ above p, (1 - C (frobValue ξ U) * X ^ U.asIdeal.inertiaDeg ℤ)) =
      (etaEuler p.val).map (Int.castRingHom ℂ) := by
  obtain ⟨ψ,rfl⟩ := Idelic.exists_classCharacter D hξ
  simp_rw [frobValue_class]
  exact class_polynomial ψ (faithful_of_ne (fun h => hne (by rw [h,map_one]))) p

end
end Level23.Artin.CubicInduction
