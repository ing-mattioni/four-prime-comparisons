module
public import Level23.UniPSReverse

/-! A unitary comparison induces a compact-inner-product preserving
equivalence of the two full spaces of smooth sections. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Principal (Mat sections normalizedInduction compactInner)

variable {v : Place} [Spec v]
namespace Param
variable (P : Param v)

def Interchange : Prop :=
  ∃ T : (normalizedInduction P.second P.first).Equiv (normalizedInduction P.first P.second),
    ∀ f h, compactInner P.first P.second (T.toLinearEquiv f) (T.toLinearEquiv h) =
      compactInner P.second P.first f h

theorem interchange_of_unitary
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (τ : Mat v →* (E ≃ₗᵢ[ℂ] E)) (j : sections P.second P.first →ₗ[ℂ] E)
    (hi : Function.Injective j)
    (hm : ∀ f h, inner ℂ (j f) (j h) = compactInner P.second P.first f h)
    (ht : ∀ g f, τ g (j f) = j (normalizedInduction P.second P.first g f))
    (hs : ∀ x : E, (∃ K : Subgroup (Mat v), IsOpen (K : Set (Mat v)) ∧ ∀ k ∈ K, τ k x = x) ↔
      x ∈ LinearMap.range j) (U : E ≃ₗᵢ[ℂ] P.H)
    (he : ∀ g x, U (τ g x) = P.π g (U x)) : P.Interchange := by
  let L : sections P.second P.first →ₗ[ℂ] P.H := U.toLinearEquiv.toLinearMap.comp j
  have hr : LinearMap.range L = LinearMap.range P.embed := by
    ext x
    obtain ⟨y,rfl⟩ := U.surjective x
    rw [← P.smooth_vectors]
    have hx : U y ∈ LinearMap.range L ↔ y ∈ LinearMap.range j := by
      exact ⟨fun ⟨f,h⟩ => ⟨f,U.injective h⟩,fun ⟨f,h⟩ => ⟨f,congrArg U h⟩⟩
    rw [hx,← hs]
    simp only [← he,U.injective.eq_iff]
  let R := LinearEquiv.ofInjective P.embed P.injective
  let S := LinearEquiv.ofInjective L (U.injective.comp hi)
  let T := S.trans ((LinearEquiv.ofEq _ _ hr).trans R.symm)
  have hT (f) : P.embed (T f) = U (j f) :=
    congrArg Subtype.val (R.apply_symm_apply ((LinearEquiv.ofEq _ _ hr) (S f)))
  have ht' (g) : T.toLinearMap ∘ₗ normalizedInduction P.second P.first g =
      normalizedInduction P.first P.second g ∘ₗ T.toLinearMap := by
    apply LinearMap.ext
    intro f
    apply P.injective
    change P.embed (T _) = P.embed (P.translate g (T f))
    rw [hT,← ht,he,← P.π_embed,hT]
  refine ⟨.mk T ht',fun f h => ?_⟩
  change P.pair (T f) (T h) = _
  rw [← P.inner_embed,hT,hT,U.inner_map_map,hm]

end Param
end
end Level23.Adelic.Uniform
