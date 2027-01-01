module
public import Level23.UniPSRecognize
public import Level23.UniPSInterchange

/-! Identification of the full smooth vectors of a unitarily equivalent
representation in either ordering, with the compact integral as inner product. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Principal (Mat sections normalizedInduction compactInner)

variable {v : Place} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def SmoothModel (ρ : Mat v →* (E ≃ₗᵢ[ℂ] E)) (χ ψ : (localRing v)ˣ →* ℂ) : Prop :=
  ∃ j : sections χ ψ →ₗ[ℂ] E, Function.Injective j ∧
    (∀ f h, inner ℂ (j f) (j h) = compactInner χ ψ f h) ∧
    (∀ g f, ρ g (j f) = j (normalizedInduction χ ψ g f)) ∧
    ∀ x : E, (∃ K : Subgroup (Mat v), IsOpen (K : Set (Mat v)) ∧ ∀ k ∈ K, ρ k x = x) ↔
      x ∈ LinearMap.range j

namespace Param
variable [Spec v] (P : Param v)

theorem ordered_equiv (s : Bool) :
    ∃ T : (normalizedInduction (P.ordered s).1 (P.ordered s).2).Equiv P.smoothRep,
      ∀ f h, P.pair (T.toLinearEquiv f) (T.toLinearEquiv h) =
        compactInner (P.ordered s).1 (P.ordered s).2 f h := by
  cases s
  · exact ⟨.refl P.smoothRep,fun _ _ => rfl⟩
  exact P.interchange

theorem transport (ρ : Mat v →* (E ≃ₗᵢ[ℂ] E)) (U : P.H ≃ₗᵢ[ℂ] E)
    (he : ∀ g x, U (P.π g x) = ρ g (U x)) (s : Bool) :
    SmoothModel ρ (P.ordered s).1 (P.ordered s).2 := by
  obtain ⟨T,ht⟩ := P.ordered_equiv s
  let j := U.toLinearEquiv.toLinearMap.comp (P.embed.comp T.toLinearEquiv.toLinearMap)
  refine ⟨j,U.injective.comp (P.injective.comp T.toLinearEquiv.injective),?_,?_,?_⟩
  · intro f h
    change inner ℂ (U (P.embed (T.toLinearEquiv f))) (U (P.embed (T.toLinearEquiv h))) = _
    rw [U.inner_map_map,P.inner_embed,ht]
  · intro g f
    change ρ g (U (P.embed (T.toLinearEquiv f))) = U (P.embed (T.toLinearEquiv _))
    rw [← he,P.π_embed]
    exact congrArg U (congrArg P.embed (DFunLike.congr_fun (T.isIntertwining' g) f).symm)
  · intro x
    obtain ⟨y,rfl⟩ := U.surjective x
    have hr : U y ∈ LinearMap.range j ↔ y ∈ LinearMap.range P.embed := by
      constructor
      · rintro ⟨f,h⟩
        exact ⟨T.toLinearEquiv f,U.injective h⟩
      rintro ⟨f,rfl⟩
      obtain ⟨z,rfl⟩ := T.toLinearEquiv.surjective f
      exact ⟨z,rfl⟩
    rw [hr,← P.smooth_vectors]
    simp only [← he,U.injective.eq_iff]

theorem transport_of_euler (ρ : Mat v →* (E ≃ₗᵢ[ℂ] E)) (U : P.H ≃ₗᵢ[ℂ] E)
    (he : ∀ g x, U (P.π g x) = ρ g (U x)) (χ ψ : (localRing v)ˣ →* ℂ)
    (hc : ∀ t, χ t * ψ t = centre v t)
    (hp : Principal.charEuler χ * Principal.charEuler ψ =
      1 - Polynomial.C (eigen v) * Polynomial.X +
        Polynomial.C (if bad v then 0 else centre v (uniformizer v)) * Polynomial.X ^ 2) :
    SmoothModel ρ χ ψ := by
  obtain ⟨s,h⟩ := (P.recognize_iff χ ψ).mp ⟨hc,hp⟩
  have hχ : χ = (P.ordered s).1 := congrArg Prod.fst h
  have hψ : ψ = (P.ordered s).2 := congrArg Prod.snd h
  rw [hχ,hψ]
  exact P.transport ρ U he s

end Param
end
end Level23.Adelic.Uniform
