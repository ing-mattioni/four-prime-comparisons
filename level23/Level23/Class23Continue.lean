module
public import Level23.Class23Euler

/-!
The level-23 comparison for any nontrivial everywhere unramified
character of the discriminant field. The global continuation is unique
even among meromorphic functions in normal form, so agrees at poles as
well as at regular points.
-/
@[expose] public section
open NumberField Ideal Polynomial Filter Complex
open scoped nonZeroDivisors Classical Topology
namespace Level23.Artin.CubicInduction
noncomputable section

/-- Meromorphic uniqueness on the connected plane, allowing poles a priori. -/
theorem meromorphic_unique {A B : ℂ → ℂ}
    (hA : MeromorphicNFOn A Set.univ) (hB : MeromorphicNFOn B Set.univ)
    (he : ∀ s : ℂ, 1 < s.re → A s = B s) : A = B := by
  let S := {s : ℂ | A =ᶠ[𝓝 s] B}
  have ho : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hc : IsClosed S := by
    apply isClosed_of_closure_subset
    intro x hx
    by_contra hn
    have h₁ := hA (Set.mem_univ x)
    have h₂ := hB (Set.mem_univ x)
    apply hn
    apply (h₁.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds h₂).mp
    apply (h₁.meromorphicAt.frequently_eq_iff_eventuallyEq h₂.meromorphicAt).mp
    rw [frequently_nhdsWithin_iff]
    refine (mem_closure_iff_frequently.mp hx).mono fun y hy ↦ ?_
    have he' : A =ᶠ[𝓝 y] B := hy
    exact ⟨he'.eq_of_nhds, fun h ↦ hn ((Set.mem_singleton_iff.mp h) ▸ hy)⟩
  have h2 : (2 : ℂ) ∈ S := by
    change ∀ᶠ s in 𝓝 (2 : ℂ), A s = B s
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with s hs
    exact he s hs
  have hS : S = Set.univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨2,h2⟩
  funext s
  have h : A =ᶠ[𝓝 s] B := show s ∈ S by rw [hS]; trivial
  exact h.eq_of_nhds

def IsHeckeProduct (ξ : Idelic.C D →ₜ* ℂ) (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → HasProd (fun U : FinitePlaceD ↦
    (1 - frobValue ξ U * (U.asIdeal.absNorm : ℂ)^(-s))⁻¹) (L s)

/-- Every nontrivial unramified character of the idele class group of D
gives the same complete list of rational local polynomials. Its
meromorphic continuation exists, is unique and is entire. -/
theorem hecke_comparison {ξ : Idelic.C D →ₜ* ℂ} (hξ : Idelic.Unramified D ξ) (hne : ξ ≠ 1) :
    (∀ p : Nat.Primes, (∏ U ∈ above p, (1 - C (frobValue ξ U) * X ^ U.asIdeal.inertiaDeg ℤ)) =
      (etaEuler p.val).map (Int.castRingHom ℂ)) ∧
    Differentiable ℂ etaL ∧ IsHeckeProduct ξ etaL ∧
    (∀ L : ℂ → ℂ, MeromorphicNFOn L Set.univ → IsHeckeProduct ξ L → L = etaL) := by
  have hprod : IsHeckeProduct ξ etaL := by
    obtain ⟨ψ,rfl⟩ := Idelic.exists_classCharacter D hξ
    intro s hs
    simp_rw [frobValue_class]
    exact class_product ψ (faithful_of_ne (fun h => hne (by rw [h,map_one]))) hs
  refine ⟨idelic_polynomial hξ hne, etaL_entire, hprod, fun L hL hp ↦ ?_⟩
  apply meromorphic_unique hL
  · exact fun z hz ↦ (analyticOnNhd_univ_iff_differentiable.mpr etaL_entire z hz).meromorphicNFAt
  · exact fun s hs ↦ (hp s hs).unique (hprod s hs)

end
end Level23.Artin.CubicInduction
