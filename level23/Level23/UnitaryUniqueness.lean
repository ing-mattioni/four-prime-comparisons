module
public import Level23.UnitaryGramTotal
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
Two unitary cyclic representations with the same cyclic coefficient
are related by a unique intertwining unitary taking one distinguished
vector to the other.
-/
@[expose] public section
namespace Level23.Gram
noncomputable section

variable {Γ E F : Type} [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
private theorem orbit_gram (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (e : E) (g h : Γ) :
    inner ℂ (π g e) (π h e) = inner ℂ e (π (g⁻¹*h) e) := by
  rw [← (π g).inner_map_map e (π (g⁻¹*h) e)]
  have he : π g (π (g⁻¹*h) e) = π h e := by
    change (π g * π (g⁻¹*h)) e = _
    rw [← map_mul,mul_inv_cancel_left]
  rw [he]

omit [Group Γ] in
private theorem realize (P : Kernel Γ) (x : Γ → E)
    (hx : ∀ g h, inner ℂ (x g) (x h) = P.K g h)
    (ht : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g, x g ∈ W) → W = ⊤) :
    ∃ U : P.Space ≃ₗᵢ[ℂ] E, ∀ g, U (P.generator g) = x g := by
  let T := (P.synth x hx).fromCompletion
  let W := LinearMap.range T.toLinearMap
  have hc : IsClosed (W : Set E) := T.isometry.isClosedEmbedding.isClosed_range
  have he := ht W hc fun g => ⟨P.generator g,P.synth_generator x hx g⟩
  exact ⟨LinearIsometryEquiv.ofSurjective T (LinearMap.range_eq_top.mp he),
    P.synth_generator x hx⟩

omit [Group Γ] [CompleteSpace E] [CompleteSpace F] in
private theorem eq_total (x : Γ → E)
    (ht : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g, x g ∈ W) → W = ⊤)
    (T S : E ≃ₗᵢ[ℂ] F) (h : ∀ g, T (x g) = S (x g)) : T = S := by
  let L := T.toLinearIsometry.toContinuousLinearMap - S.toLinearIsometry.toContinuousLinearMap
  have he := ht L.ker L.isClosed_ker fun g => sub_eq_zero.mpr (h g)
  apply LinearIsometryEquiv.ext
  intro y
  exact sub_eq_zero.mp (show y ∈ L.ker from he.symm ▸ Submodule.mem_top)

theorem cyclic_equivalence (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (ρ : Γ →* (F ≃ₗᵢ[ℂ] F))
    (e : E) (f : F)
    (he : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g, π g e ∈ W) → W = ⊤)
    (hf : ∀ W : Submodule ℂ F, IsClosed (W : Set F) → (∀ g, ρ g f ∈ W) → W = ⊤)
    (h : ∀ g, inner ℂ e (π g e) = inner ℂ f (ρ g f)) :
    ∃! U : E ≃ₗᵢ[ℂ] F, U e = f ∧ ∀ g x, U (π g x) = ρ g (U x) := by
  let P := ofFamily (fun g t => inner ℂ e (π (g⁻¹*t) e)) (fun g => π g e) (orbit_gram π e)
  obtain ⟨T,hT⟩ := realize P (fun g => π g e) (orbit_gram π e) he
  obtain ⟨S,hS⟩ := realize P (fun g => ρ g f)
    (fun g t => (orbit_gram ρ f g t).trans (h (g⁻¹*t)).symm) hf
  let U := T.symm.trans S
  have hu (g : Γ) : U (π g e) = ρ g f := by
    change S (T.symm (π g e)) = _
    rw [← hT,T.symm_apply_apply,hS]
  refine ⟨U,⟨by simpa using hu 1,?_⟩,?_⟩
  · intro g x
    have hc : (π g).trans U = U.trans (ρ g) := by
      apply eq_total (fun t => π t e) he
      intro t
      change U (π g (π t e)) = ρ g (U (π t e))
      rw [hu t]
      change U ((π g * π t) e) = (ρ g * ρ t) f
      rw [← map_mul,← map_mul,hu]
    exact DFunLike.congr_fun hc x
  · rintro V ⟨hv,hv'⟩
    apply eq_total (fun g => π g e) he
    intro g
    rw [hv',hv,hu]

end
end Level23.Gram
