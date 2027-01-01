module
public import Level23.AutomorphicOrbit
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
The Hilbert completion of the space of adelic translates, in the norm
specified by an invariant positive definite Petersson form.
-/
@[expose] public section
open scoped ComplexConjugate InnerProductSpace
open UniformSpace
namespace Level23.Adelic.Automorphic
noncomputable section

/-- Invariant inner product on the actual orbit span. Its matrix coefficients
are continuous for the adelic topology on the group. -/
structure Form where
  B : space → space → ℂ
  symm : ∀ f h, conj (B h f) = B f h
  add : ∀ f h v, B (f+h) v = B f v + B h v
  smul : ∀ f h (a : ℂ), B (a • f) h = conj a * B f h
  positive : ∀ f, f ≠ 0 → 0 < (B f f).re
  invariant : ∀ f h g, B (action g f) (action g h) = B f h
  coeff : ∀ f h, Continuous (fun g => B f (action g h))

namespace Form
variable (B : Form)

/-- A type copy avoids confounding the norm topology with pointwise
convergence in the ambient space of all complex-valued functions. -/
def Pre (_ : Form) : Type := ↥space

instance : AddCommGroup B.Pre := inferInstanceAs (AddCommGroup space)
instance : Module ℂ B.Pre := inferInstanceAs (Module ℂ space)

/-- Algebraic identification before completion. -/
def idPre : space ≃ₗ[ℂ] B.Pre := LinearEquiv.refl ℂ space

theorem zero_left (f : space) : B.B 0 f = 0 := by
  simpa using B.smul f f 0

@[instance_reducible] def core : InnerProductSpace.Core ℂ B.Pre where
  inner f h := B.B (B.idPre.symm f) (B.idPre.symm h)
  conj_inner_symm f h := B.symm _ _
  add_left f h v := B.add _ _ _
  smul_left f h a := B.smul _ _ _
  re_inner_nonneg f := by
    change 0 ≤ (B.B (B.idPre.symm f) (B.idPre.symm f)).re
    by_cases h : B.idPre.symm f = 0
    · simp [h,B.zero_left]
    exact (B.positive _ h).le
  definite f hf := by
    by_contra hn
    have h := B.positive (B.idPre.symm f) (by simpa using hn)
    change B.B (B.idPre.symm f) (B.idPre.symm f) = 0 at hf
    rw [hf] at h
    exact lt_irrefl _ h

instance : NormedAddCommGroup B.Pre := B.core.toNormedAddCommGroup
instance : InnerProductSpace ℂ B.Pre := InnerProductSpace.ofCore B.core.toCore

/-- The completion with respect to the Petersson norm. -/
abbrev H := Completion B.Pre

def embed : space →ₗ[ℂ] B.H :=
  (Completion.toComplₗᵢ : B.Pre →ₗᵢ[ℂ] B.H).toLinearMap.comp B.idPre.toLinearMap

theorem inner_embed (f h : space) :
    inner ℂ (B.embed f) (B.embed h) = B.B f h :=
  Completion.inner_coe (B.idPre f) (B.idPre h)

theorem injective : Function.Injective B.embed :=
  (Completion.toComplₗᵢ : B.Pre →ₗᵢ[ℂ] B.H).injective.comp B.idPre.injective

theorem dense : DenseRange B.embed :=
  (Completion.denseRange_coe (α := B.Pre)).comp B.idPre.surjective.denseRange
    (Completion.continuous_coe B.Pre)

def vector : B.H := B.embed generator
theorem vector_ne_zero : B.vector ≠ 0 :=
  fun h => generator_ne_zero (B.injective (h.trans (map_zero B.embed).symm))

end Form
end
end Level23.Adelic.Automorphic
