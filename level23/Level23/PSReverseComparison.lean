module
public import Level23.PSReverseCoeff
public import Level23.PSReverseSimple

/-! The ramified-first normalized induction with the Haar metric and its unitary equivalence. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSOpp (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

open Orbit Automorphic Automorphic.Tensor
namespace Param
variable (P : Param place23)

def reverseEmbed : reverseSmooth →ₗ[ℂ] P.H :=
  P.embed.comp P.reverseEquiv.toLinearMap

theorem reverseInner (f h : reverseSmooth) :
    inner ℂ (P.reverseEmbed f) (P.reverseEmbed h) = reversePair f h :=
  (P.inner_embed _ _).trans (P.reverse_isometry f h)

theorem reverseDense : DenseRange P.reverseEmbed := by
  intro x
  have he : Set.range P.reverseEmbed = Set.range P.embed := by
    ext y
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨P.reverseEquiv f,rfl⟩
    rintro ⟨f,rfl⟩
    exact ⟨P.reverseEquiv.symm f,congrArg P.embed (P.reverseEquiv.apply_symm_apply f)⟩
  rw [he]
  exact P.dense x

theorem reverseEmbed_injective : Function.Injective P.reverseEmbed :=
  P.injective.comp P.reverseEquiv.injective

theorem twist_translate (g : M23) (f : reverseSmooth) :
    P.twist g (P.reverseEmbed f) = P.reverseEmbed (reverseTranslate g f) := by
  change P.twist g (P.embed (P.reverseEquiv f)) = P.embed (P.reverseEquiv (reverseTranslate g f))
  rw [P.reverse_intertwines,map_smul,twist_apply,π_embed]

def reversedSection : reverseSmooth :=
  P.reverseEquiv.symm (P.scalar • P.translate W23 P.seed)

theorem reversedSection_value (g : M23) :
    P.reversedSection.val g = centre place23 g.det * (P.scalar * P.standard (g * W23)) := rfl

theorem reversedSection_image : P.reverseEmbed P.reversedSection = P.fricke := by
  rw [fricke,act_unit,← map_smul]
  exact congrArg P.embed (P.reverseEquiv.apply_symm_apply _)

theorem reversedSection_level (k : M23) (hk : k ∈ levelP place23) :
    reverseTranslate k P.reversedSection = P.reversedSection := by
  apply P.reverseEmbed_injective
  rw [← twist_translate,reversedSection_image,rev_level _ _ hk]

theorem reverse_comparison :
    ∃! T : P.H ≃ₗᵢ[ℂ] Yp place23,
      T P.fricke = primeVector place23 1 ∧
        ∀ g x, T (P.twist g x) = primeAction place23 g (T x) :=
  finite_reconstruction place23 P.twist P.fricke P.twist_total P.reversed_explicit

def reverseMap : P.H ≃ₗᵢ[ℂ] Yp place23 := P.reverse_comparison.choose

theorem reverseMap_fricke : P.reverseMap P.fricke = primeVector place23 1 :=
  P.reverse_comparison.choose_spec.1.1

theorem reverseMap_act (g : M23) (x : P.H) :
    P.reverseMap (P.twist g x) = primeAction place23 g (P.reverseMap x) :=
  P.reverse_comparison.choose_spec.1.2 g x

theorem reversed_joint : Continuous (fun p : M23 × P.H => P.twist p.1 p.2) := by
  apply P.reverseMap.isometry.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def,reverseMap_act]
  have hu : Continuous (fun p : M23 × P.H => (p.1, P.reverseMap p.2)) :=
    continuous_fst.prodMk (P.reverseMap.continuous.comp continuous_snd)
  have he := (primeAction_cont place23).comp hu
  exact he

end Param

end
end Level23.Adelic.Principal
