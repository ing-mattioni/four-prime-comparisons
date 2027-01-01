module
public import Level23.HardyCompact
public import Level23.IdelicOrientation

/-! The inducing characters used at the complex place are the restrictions
of the very same idelic order-three characters as at finite places. -/
@[expose] public section
open NumberField Representation
open scoped ComplexConjugate
namespace Level23
noncomputable section

namespace WReal

theorem embed_injective : Function.Injective embed := by
  intro z w he
  exact congrArg (fun x : WReal => x.1) he

theorem embed_continuous : Continuous embed :=
  (show Continuous (fun z : ℂˣ => (z,false)) from continuous_id.prodMk continuous_const)

def complexSubgroup : ℂˣ ≃* embed.range := MonoidHom.ofInjective embed_injective

theorem complexSubgroup_iff (w : WReal) : w ∈ embed.range ↔ component w = false := by
  constructor
  · rintro ⟨_,rfl⟩
    exact component_embed _
  · intro h
    obtain ⟨z,hz|hz⟩ := decomposition w
    · exact ⟨z,hz.symm⟩
    · simp [hz] at h

end WReal

namespace Artin.CubicInduction

theorem complex_place_D (v : InfinitePlace D) : v.IsComplex := by
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro hv
  let φ := InfinitePlace.embedding_of_isReal hv
  let s : D := ⟨d,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hs : s^2 = -23 := by
    apply Subtype.ext
    exact d_sq
  have he : φ s ^ 2 = -23 := by rw [← map_pow,hs,map_neg,map_ofNat]
  linarith [sq_nonneg (φ s)]

def idelicAtComplex (v : InfinitePlace D) : WReal.embed.range →* Idelic.C D :=
  (IdeleClassGroup.ofCompletion (𝓞 D) D v).comp
    ((Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (complex_place_D v)).symm.toMonoidHom).comp WReal.complexSubgroup.symm.toMonoidHom)

theorem atComplex_trivial (v : InfinitePlace D) (ξ : Idelic.C D →ₜ* ℂ)
    (hξ : Idelic.Unramified D ξ) : ξ.toMonoidHom.comp (idelicAtComplex v) = 1 := by
  obtain ⟨ψ,rfl⟩ := Idelic.exists_classCharacter D hξ
  exact MonoidHom.ext fun _ => Idelic.classCharacter_infinite D ψ v _

theorem atComplex_induces (v : InfinitePlace D) (ξ : Idelic.C D →ₜ* ℂ)
    (hξ : Idelic.Unramified D ξ) :
    Nonempty ((ind WReal.embed.range.subtype
      (Monomial.line (ξ.toMonoidHom.comp (idelicAtComplex v)))).Equiv WReal.parameter) := by
  rw [atComplex_trivial v ξ hξ]
  exact ⟨WReal.inducedParameter⟩

theorem oriented_at_infinity (v : InfinitePlace D) (ξ : Idelic.C D →ₜ* ℂ)
    (hξ : ξ = orientedHecke ∨ ξ = orientedHecke^2) :
    Nonempty ((ind WReal.embed.range.subtype
      (Monomial.line (ξ.toMonoidHom.comp (idelicAtComplex v)))).Equiv WReal.parameter) := by
  apply atComplex_induces
  rcases hξ with rfl|rfl
  · exact orientedHecke_unramified
  · rw [orientedHecke,← map_pow (Idelic.classCharacter D)]
    exact Idelic.unramified _ _

end Artin.CubicInduction
end
end Level23
