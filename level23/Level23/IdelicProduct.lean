module
public import Level23.Class23Euler
public import Level23.IdelicFrobenius

/-!
# The level-23 Hecke Euler product over individual places of the quadratic field

For every nontrivial continuous character on the idele class group of D
that is trivial on the combined infinite and finite-unit subgroup, the
individual Euler factors have product equal to the L-series of the eta
product. The choices of local uniformizers are arbitrary.
-/
@[expose] public section
open NumberField Representation Level23.Monomial Polynomial
open scoped nonZeroDivisors Classical
namespace Level23.Artin.CubicInduction
noncomputable section

def heckeTerm (ξ : Idelic.C D →ₜ* ℂ) (s : ℂ) (U : FinitePlaceD) : ℂ :=
  (1 - frobValue ξ U * (U.asIdeal.absNorm : ℂ) ^ (-s))⁻¹

theorem idelic_product {ξ : Idelic.C D →ₜ* ℂ} (hξ : Idelic.Unramified D ξ) (hne : ξ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) : HasProd (heckeTerm ξ s) (etaL s) := by
  obtain ⟨ψ,rfl⟩ := Idelic.exists_classCharacter D hξ
  have hψ := faithful_of_ne (ψ := ψ) (fun h => hne (by rw [h,map_one]))
  unfold heckeTerm
  simp_rw [frobValue_class]
  exact class_product ψ hψ hs

theorem idelic_product_any_uniformizers {ξ : Idelic.C D →ₜ* ℂ}
    (hξ : Idelic.Unramified D ξ) (hne : ξ ≠ 1) {s : ℂ} (hs : 1 < s.re)
    (π : ∀ U : FinitePlaceD, (U.adicCompletion D)ˣ)
    (hπ : ∀ U, Valued.v (π U).val = WithZero.exp (-1 : ℤ)) :
    HasProd (fun U : FinitePlaceD =>
      (1 - ξ (IdeleClassGroup.ofAdicCompletion (𝓞 D) D U (π U)) *
        (U.asIdeal.absNorm : ℂ)^(-s))⁻¹) (etaL s) := by
  simp_rw [← fun U => frobValue_independent hξ U (π U) (hπ U)]
  exact idelic_product hξ hne hs

theorem orientedHecke_nontrivial : orientedHecke ≠ 1 := by
  intro h
  have ht := orientedHecke_order
  rw [h, orderOf_one] at ht
  contradiction

theorem oppositeHecke_nontrivial : orientedHecke ^ 2 ≠ 1 := by
  intro h
  have h2 := orderOf_dvd_of_pow_eq_one h
  rw [orientedHecke_order] at h2
  exact (by decide : ¬ (3:ℕ) ∣ 2) h2

theorem oriented_products {s : ℂ} (hs : 1 < s.re) :
    HasProd (heckeTerm orientedHecke s) (etaL s) ∧
    HasProd (heckeTerm (orientedHecke ^ 2) s) (etaL s) := by
  have hu : Idelic.Unramified D (orientedHecke ^ 2) := by
    rw [orientedHecke, ← map_pow (Idelic.classCharacter D)]
    exact Idelic.unramified _ _
  exact ⟨idelic_product orientedHecke_unramified orientedHecke_nontrivial hs,
    idelic_product hu oppositeHecke_nontrivial hs⟩

theorem idelic_level23 {ξ : Idelic.C D →ₜ* ℂ} (hξ : Idelic.Unramified D ξ)
    (hne : ξ ≠ 1) :
    orderOf ξ = 3 ∧ (∀ x, ‖ξ x‖ = 1) ∧
    (∀ p : Nat.Primes, (∏ U ∈ above p,
      (1 - C (frobValue ξ U) * X ^ U.asIdeal.inertiaDeg ℤ)) =
        (etaEuler p.val).map (Int.castRingHom ℂ)) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (heckeTerm ξ s) (etaL s)) ∧
    ∃ ψ : Cl →* ℂ, ξ = Idelic.classCharacter D ψ ∧ Function.Injective ψ ∧
      Nonempty ((ind H.subtype (line (ψ.comp oriented.symm.toMonoidHom))).Equiv rho) ∧
      Nonempty ((ind Habs.subtype (line ((ψ.comp oriented.symm.toMonoidHom).comp
        (restriction.subgroupComap H)))).Equiv absoluteRho) := by
  refine ⟨?_,?_,idelic_polynomial hξ hne,fun _ hs => idelic_product hξ hne hs,?_⟩
  · obtain ⟨ψ,rfl⟩ := Idelic.exists_classCharacter D hξ
    have h : ψ ≠ 1 := fun h => hne (by rw [h,map_one])
    rw [Idelic.orderOf_classCharacter]
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    refine orderOf_eq_prime ?_ h
    apply MonoidHom.ext
    intro c
    rw [MonoidHom.pow_apply, ← map_pow, ← class_card, pow_card_eq_one', map_one]
    rfl
  · obtain ⟨ψ,rfl⟩ := Idelic.exists_classCharacter D hξ
    exact Idelic.norm_classCharacter D ψ
  · obtain ⟨ψ,rfl⟩ := Idelic.exists_classCharacter D hξ
    have h : ψ ≠ 1 := fun h => hne (by rw [h,map_one])
    exact ⟨ψ,rfl,faithful_of_ne h,orientation_induces ψ h⟩

end
end Level23.Artin.CubicInduction
