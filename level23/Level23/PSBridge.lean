module
public import Level23.PSInduction
public import Level23.PSSmoothTarget

/-! The same smooth intertwining statement for either ordering, at all finite places. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSBridge (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

open Automorphic Automorphic.Tensor

/-- An equivalence onto the smooth automorphic vectors preserving exactly
the Haar inner product on the maximal compact. -/
def Matches (α β : LocalChar v) : Prop :=
  ∃ T : (normalizedInduction α β).Equiv (smoothLocalRep v),
    ∀ f h, inner ℂ (T.toLinearEquiv f).val (T.toLinearEquiv h).val = compactInner α β f h

theorem matches_of_map (α β : LocalChar v) (T : sections α β →ₗ[ℂ] Yp v)
    (hi : Function.Injective T) (hr : LinearMap.range T = orbitSpace v)
    (ht : ∀ g f, T (rightTranslation α β g f) = primeAction v g (T f))
    (hn : ∀ f h, inner ℂ (T f) (T h) = compactInner α β f h) : Matches α β := by
  let L : sections α β →ₗ[ℂ] orbitSpace v :=
    T.codRestrict _ (fun x => hr ▸ (show T x ∈ LinearMap.range T from ⟨x,rfl⟩))
  have hl : Function.Bijective L := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩
    intro x
    have hx : x.val ∈ LinearMap.range T := hr.symm ▸ x.property
    obtain ⟨f,hf⟩ := hx
    exact ⟨f,Subtype.ext hf⟩
  let U := LinearEquiv.ofBijective L hl
  have he (g) : U.toLinearMap ∘ₗ (normalizedInduction α β g) =
      (smoothLocalRep v g) ∘ₗ U.toLinearMap :=
    LinearMap.ext (fun f => Subtype.ext (ht g f))
  exact ⟨.mk U he,hn⟩

namespace Param
variable (P : Param v)

theorem matches_local : Matches P.first P.second := by
  refine matches_of_map _ _ P.toLocal (P.intertwiner.injective.comp P.injective)
    P.toLocal_range P.toLocal_act ?_
  intro f h
  exact (P.intertwiner.inner_map_map (P.embed f) (P.embed h)).trans (P.inner_embed _ _)

theorem both_orders (swapped : Bool) :
    Matches (P.ordered swapped).1 (P.ordered swapped).2 := by
  cases swapped
  · exact P.matches_local
  change Matches P.second P.first
  by_cases hv : v = place23
  · subst v
    rw [P.ramified.1,P.ramified.2]
    refine matches_of_map _ _ P.oppositeLocal
      (P.reverseMap.injective.comp P.reverseEmbed_injective)
      P.oppositeLocal_range P.oppositeLocal_act ?_
    intro f h
    exact (P.reverseMap.inner_map_map (P.reverseEmbed f) (P.reverseEmbed h)).trans
      (P.reverseInner _ _)
  exact (P.swap hv).matches_local

end Param

end
end Level23.Adelic.Principal
