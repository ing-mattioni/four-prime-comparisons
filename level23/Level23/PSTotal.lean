module
public import Level23.PSCyclic
public import Level23.PSAction

/-! Density of the level orbit in the full unitary principal series. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSTotal (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

namespace Param
variable (P : Param v)

theorem smooth_total (V : Submodule ℂ P.smooth) (hV : ∀ g, P.translate g P.seed ∈ V) :
    V = ⊤ := by
  have hs : P.smooth ≤ V.map P.smooth.subtype := by
    conv_lhs => rw [← P.standard_cyclic]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact ⟨_,hV g,rfl⟩
  apply top_unique
  intro f _
  obtain ⟨u,hu,he⟩ := hs f.property
  exact (show u = f from Subtype.ext he) ▸ hu

theorem total (W : Submodule ℂ P.H) (hc : IsClosed (W : Set P.H))
    (hw : ∀ g, P.π g P.unit ∈ W) : W = ⊤ := by
  have ht : W.comap P.embed = ⊤ := by
    apply P.smooth_total
    intro g
    have hh := W.smul_mem P.scalar⁻¹ (hw g)
    rw [P.act_unit,smul_smul,inv_mul_cancel₀ P.scalar_ne,one_smul] at hh
    exact hh
  apply top_unique
  intro x _
  refine P.dense.induction_on (p := fun y => y ∈ W) x hc ?_
  intro f
  change f ∈ W.comap P.embed
  rw [ht]
  exact Submodule.mem_top

end Param

end
end Level23.Adelic.Principal
