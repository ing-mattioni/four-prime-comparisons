module
public import Level23.PSReverseComparison
public import Level23.PSHilbertAdmissible

/-! The image of smooth induction is exactly the smooth vectors of the automorphic local representation. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSImg (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

open Automorphic Automorphic.Tensor

def orbitSpace (v : Place) : Submodule ℂ (Yp v) :=
  Submodule.span ℂ (Set.range fun g => primeAction v g (primeVector v 1))

theorem orbit_stable (g : Mat v) {x : Yp v} (h : x ∈ orbitSpace v) :
    primeAction v g x ∈ orbitSpace v := by
  unfold orbitSpace at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k,rfl⟩ := hy
    refine Submodule.subset_span ⟨g*k,?_⟩
    dsimp only
    rw [map_mul]
    rfl
  | zero => rw [map_zero]; exact (orbitSpace v).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (orbitSpace v).add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact (orbitSpace v).smul_mem _ hx

theorem base_mem (v : Place) : primeVector v 1 ∈ orbitSpace v :=
  Submodule.subset_span ⟨1,by dsimp only; rw [map_one]; rfl⟩

theorem base_ne (v : Place) : primeVector v 1 ≠ 0 := by
  intro h
  have he := prime_unit v 1
  simp [h] at he

theorem orbit_range {E : Type} [AddCommGroup E] [Module ℂ E] (T : E →ₗ[ℂ] Yp v)
    (ρ : Representation ℂ (Mat v) E)
    (hi : ∀ W : Submodule ℂ E, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (ht : ∀ g x, T (ρ g x) = primeAction v g (T x))
    (h : ∃ f, T f = primeVector v 1) : LinearMap.range T = orbitSpace v := by
  obtain ⟨f,hf⟩ := h
  have hw : (orbitSpace v).comap T = ⊤ := by
    refine (hi _ ?_).resolve_left ?_
    · intro g x hx
      change T _ ∈ orbitSpace v
      rw [ht]
      exact orbit_stable _ hx
    · intro he
      have hm : f ∈ (orbitSpace v).comap T := by
        change T f ∈ orbitSpace v
        rw [hf]
        exact base_mem v
      rw [he,Submodule.mem_bot] at hm
      rw [hm,map_zero] at hf
      exact base_ne v hf.symm
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change x ∈ (orbitSpace v).comap T
    rw [hw]
    exact Submodule.mem_top
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact ⟨_,(ht g f).trans (congrArg (primeAction v g) hf)⟩

namespace Param
variable (P : Param v)

def toLocal : P.smooth →ₗ[ℂ] Yp v :=
  P.intertwiner.toLinearEquiv.toLinearMap.comp P.embed

theorem toLocal_act (g : Mat v) (f : P.smooth) :
    P.toLocal (P.translate g f) = primeAction v g (P.toLocal f) := by
  change P.intertwiner (P.embed _) = primeAction v g (P.intertwiner (P.embed f))
  rw [← π_embed,intertwines]

theorem toLocal_range : LinearMap.range P.toLocal = orbitSpace v :=
  orbit_range P.toLocal P.smoothRep P.smooth_irreducible P.toLocal_act
    ⟨P.scalar • P.seed,by
      change P.intertwiner (P.embed _) = _
      rw [map_smul]
      exact P.intertwiner_unit⟩

def oppositeLocal (Q : Param place23) : reverseSmooth →ₗ[ℂ] Yp place23 :=
  Q.reverseMap.toLinearEquiv.toLinearMap.comp Q.reverseEmbed

theorem oppositeLocal_act (Q : Param place23) (g : M23) (f : reverseSmooth) :
    Q.oppositeLocal (reverseTranslate g f) = primeAction place23 g (Q.oppositeLocal f) := by
  change Q.reverseMap (Q.reverseEmbed _) = primeAction place23 g (Q.reverseMap (Q.reverseEmbed f))
  rw [← Q.twist_translate,Q.reverseMap_act]

theorem oppositeLocal_range (Q : Param place23) :
    LinearMap.range Q.oppositeLocal = orbitSpace place23 :=
  orbit_range Q.oppositeLocal reverseRep reverse_irreducible Q.oppositeLocal_act
    ⟨Q.reversedSection,by
      change Q.reverseMap (Q.reverseEmbed _) = _
      rw [Q.reversedSection_image,Q.reverseMap_fricke]⟩

end Param

end
end Level23.Adelic.Principal
