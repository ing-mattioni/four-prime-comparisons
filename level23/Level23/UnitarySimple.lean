module
public import Level23.UnitaryReduction
public import Level23.DimensionArch
public import Level23.LatticeHolomorphic

/-! Irreducibility by the joint level and weight type. -/
@[expose] public section
open UpperHalfPlane
open scoped Manifold
namespace Level23.Adelic.Automorphic.Form
noncomputable section
variable (B : Form)

/-- One-dimensionality of the joint type in the whole Hilbert completion. -/
def SimpleType : Prop :=
  ∀ u : B.H, (∀ k : K1, B.π (inc k) u = u) →
    (∀ k : G ℝ, 0 < k.det.val → k • I = I →
      B.π (join k 1) u = ((Real.sqrt k.det.val : ℂ) / denom k I) • u) →
    ∃ c : ℂ, u = c • B.vector

theorem simple_type_of_holomorphic (hh : ∀ L : B.H →L[ℂ] ℂ,
    MDiff (fun z : ℍ => L (B.π (point z) B.vector) / (Real.sqrt z.im : ℂ))) :
    B.SimpleType :=
  B.one_dimensional point_holomorphic (B.arch_cancel hh)

theorem irreducible_of_type (h : B.SimpleType) : B.Irreducible := by
  refine B.irreducible_of_unique_line (fun u hu => h u (fun k => ?_) hu.weight)
  exact hu.level (inc k) (arch_join 1 k) (by
    change finitePart (join 1 k) ∈ K1
    rw [finite_join]
    exact k.property)

theorem irreducible_of_holomorphic (hh : ∀ L : B.H →L[ℂ] ℂ,
    MDiff (fun z : ℍ => L (B.π (point z) B.vector) / (Real.sqrt z.im : ℂ))) :
    B.Irreducible :=
  B.irreducible_of_type (B.simple_type_of_holomorphic hh)

end
end Level23.Adelic.Automorphic.Form
