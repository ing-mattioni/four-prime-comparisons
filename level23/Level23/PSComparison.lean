module
public import Level23.PSTotal
public import Level23.PSEigen
public import Level23.PSSphericalIndependent
public import Level23.UnitaryReconstruction
public import Level23.PSCharClass

/-! Unitary identification at every finite place, including the conductor-one case. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSCompare (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

open Orbit Automorphic Automorphic.Tensor
namespace Param
variable (P : Param v)

theorem coefficient (g : Mat v) : P.coeff g = finiteAnswer v g :=
  spherical_unique v P.coeff P.coeff_one P.coeff_left P.coeff_right
    P.coeff_center P.coeff_inv P.coeff_hecke g

/-- The unitary map from the full completion, uniquely specified on the newvector. -/
theorem comparison :
    ∃! T : P.H ≃ₗᵢ[ℂ] Yp v,
      T P.unit = primeVector v 1 ∧ ∀ g x, T (P.π g x) = primeAction v g (T x) :=
  finite_reconstruction v P.π P.unit P.total P.coefficient

def intertwiner : P.H ≃ₗᵢ[ℂ] Yp v := P.comparison.choose

theorem intertwiner_unit : P.intertwiner P.unit = primeVector v 1 :=
  P.comparison.choose_spec.1.1

theorem intertwines (g : Mat v) (x : P.H) :
    P.intertwiner (P.π g x) = primeAction v g (P.intertwiner x) :=
  P.comparison.choose_spec.1.2 g x

theorem intertwiner_unique (T : P.H ≃ₗᵢ[ℂ] Yp v) (h : T P.unit = primeVector v 1)
    (ht : ∀ g x, T (P.π g x) = primeAction v g (T x)) :
    T = P.intertwiner := P.comparison.choose_spec.2 _ ⟨h,ht⟩

theorem joint : Continuous (fun p : Mat v × P.H => P.π p.1 p.2) := by
  apply P.intertwiner.isometry.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def,intertwines]
  have hu : Continuous (fun p : Mat v × P.H => (p.1, P.intertwiner p.2)) :=
    continuous_fst.prodMk (P.intertwiner.continuous.comp continuous_snd)
  have he := (primeAction_cont v).comp hu
  exact he

theorem irreducible (W : Submodule ℂ P.H) (hc : IsClosed (W : Set P.H))
    (hw : ∀ g, ∀ x ∈ W, P.π g x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let V := W.map P.intertwiner.toLinearEquiv.toLinearMap
  have hc' : IsClosed (V : Set (Yp v)) :=
    P.intertwiner.isometry.isClosedEmbedding.isClosedMap _ hc
  have hw' : ∀ g, ∀ x ∈ V, primeAction v g x ∈ V := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,hw g x hx,P.intertwines g x⟩
  rcases primeAction_simple v V hc' hw' with h|h
  · left
    apply bot_unique
    intro x hx
    have hm : P.intertwiner x ∈ V := ⟨x,hx,rfl⟩
    rw [h,Submodule.mem_bot] at hm
    exact (Submodule.mem_bot ℂ).mpr (P.intertwiner.injective
      (hm.trans (map_zero P.intertwiner).symm))
  right
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := (show P.intertwiner x ∈ V by rw [h]; exact Submodule.mem_top)
  exact (show y = x from P.intertwiner.injective he) ▸ hy

theorem ordered_equivalence (Q : Param v) :
    ∃! T : P.H ≃ₗᵢ[ℂ] Q.H, T P.unit = Q.unit ∧
      ∀ g x, T (P.π g x) = Q.π g (T x) :=
  Gram.cyclic_equivalence P.π Q.π P.unit Q.unit P.total Q.total
    (fun g => (P.coefficient g).trans (Q.coefficient g).symm)

end Param

end
end Level23.Adelic.Principal
