module
public import Level23.AdelicExpansion
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.L2Space

/-!
A separating family of rational frequencies determines continuous
functions on the compact adelic quotient. The proof uses uniform density
followed by continuity of the pairing in L² and full support of Haar measure.
-/
@[expose] public section
open MeasureTheory ContinuousMap Algebra Submodule Set
open scoped ComplexConjugate InnerProductSpace
namespace Level23.Adelic
noncomputable section

section Compact
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The linear span is dense because it is a unital star algebra. -/
theorem separating_dense (θ : ℚ → C(X, ℂ))
    (h0 : ∀ a, θ 0 a = 1) (hmul : ∀ q r a, θ (q+r) a = θ q a * θ r a)
    (hconj : ∀ q a, θ (-q) a = conj (θ q a))
    (hsep : ∀ {a b : X}, a ≠ b → ∃ q, θ q a ≠ θ q b) :
    (span ℂ (range θ)).topologicalClosure = ⊤ := by
  let S : StarSubalgebra ℂ C(X, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (range θ)
      star_mem' := by
        change Algebra.adjoin ℂ (range θ) ≤ star (Algebra.adjoin ℂ (range θ))
        refine adjoin_le ?_
        rintro _ ⟨q,rfl⟩
        exact subset_adjoin ⟨-q,ContinuousMap.ext (hconj q)⟩ }
  have hs : S.toSubalgebra.toSubmodule = span ℂ (range θ) := by
    change (Algebra.adjoin ℂ (range θ)).toSubmodule = _
    apply adjoin_eq_span_of_subset
    refine Subset.trans ?_ Submodule.subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨0,ContinuousMap.ext h0⟩ ?_ hx
    rintro _ _ _ _ ⟨q,rfl⟩ ⟨r,rfl⟩
    exact ⟨q+r,ContinuousMap.ext (hmul q r)⟩
  have hp : S.SeparatesPoints := by
    intro x y hxy
    obtain ⟨q,hq⟩ := hsep hxy
    refine ⟨_,⟨θ q,?_,rfl⟩,hq⟩
    exact subset_adjoin ⟨q,rfl⟩
  rw [← hs]
  exact congrArg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hp)

/-- Orthogonality to a uniformly total family implies pointwise vanishing
for any finite measure with full support. -/
theorem zero_of_total {ι : Type*} [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (θ : ι → C(X, ℂ)) (hd : (span ℂ (range θ)).topologicalClosure = ⊤)
    (f : C(X, ℂ)) (h : ∀ q, (∫ a, f a * conj (θ q a) ∂ν) = 0) : f = 0 := by
  let L := ContinuousMap.toLp (E := ℂ) 2 ν ℂ
  let S := {g : C(X, ℂ) | ⟪L g, L f⟫_ℂ = 0}
  have hs : IsClosed S := isClosed_eq (L.continuous.inner continuous_const) continuous_const
  have hspan : ↑(span ℂ (range θ)) ⊆ S := by
    intro g hg
    change ⟪L g, L f⟫_ℂ = 0
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨q,rfl⟩ := hg
      exact (ContinuousMap.inner_toLp ν (θ q) f).trans (h q)
    | zero => rw [map_zero,inner_zero_left]
    | add x y _ _ hx hy => rw [map_add,inner_add_left,hx,hy,zero_add]
    | smul a x _ hx => rw [map_smul,inner_smul_left,hx,mul_zero]
  have hmem : f ∈ (span ℂ (range θ)).topologicalClosure := by rw [hd]; trivial
  have hz : ⟪L f,L f⟫_ℂ = 0 := closure_minimal hspan hs hmem
  have hin : Function.Injective L := ContinuousMap.toLp_injective ν
  exact hin ((inner_self_eq_zero.mp hz).trans (map_zero L).symm)

end Compact

theorem separating_fourier (θ : ℚ → CircleA → ℂ)
    (hc : ∀ q, Continuous (θ q)) (h0 : ∀ a, θ 0 a = 1)
    (hmul : ∀ q r a, θ (q+r) a = θ q a * θ r a)
    (hconj : ∀ q a, θ (-q) a = conj (θ q a))
    (hsep : ∀ {a b : CircleA}, a ≠ b → ∃ q, θ q a ≠ θ q b)
    (f : CircleA → ℂ) (hf : Continuous f)
    (h : ∀ q, (∫ a, f a * conj (θ q a) ∂μ) = 0) : f = 0 := by
  let χ : ℚ → C(CircleA, ℂ) := fun q => ⟨θ q,hc q⟩
  have hd := separating_dense χ h0 hmul hconj hsep
  have he := zero_of_total (Measure.addHaar : Measure CircleA) χ hd ⟨f,hf⟩ h
  exact congrArg DFunLike.coe he

end
end Level23.Adelic
