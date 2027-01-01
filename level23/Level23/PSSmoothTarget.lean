module
public import Level23.PSImage

/-! Characterization and density of the common smooth automorphic target. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSSm (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

open Automorphic Automorphic.Tensor

theorem orbit_smooth (x : Yp v) :
    x ∈ orbitSpace v ↔ ∃ U : Subgroup (Mat v), IsOpen (U : Set (Mat v)) ∧
      ∀ k ∈ U, primeAction v k x = x := by
  let P := parameter v
  obtain ⟨y,rfl⟩ := P.intertwiner.surjective x
  rw [← P.toLocal_range]
  have he : P.intertwiner y ∈ LinearMap.range P.toLocal ↔ y ∈ LinearMap.range P.embed := by
    constructor
    · rintro ⟨f,h⟩
      exact ⟨f,P.intertwiner.injective h⟩
    rintro ⟨f,rfl⟩
    exact ⟨_,rfl⟩
  rw [he,← P.smooth_vectors]
  simp only [← P.intertwines,P.intertwiner.injective.eq_iff]

theorem orbit_dense (v : Place) : Dense (orbitSpace v : Set (Yp v)) := by
  have he : Submodule.topologicalClosure (orbitSpace v) = ⊤ := by
    apply prime_total v _ (Submodule.isClosed_topologicalClosure _)
    intro g
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨g,by dsimp only; rw [primeAction_vector,mul_one]⟩
  intro x
  change x ∈ (orbitSpace v).topologicalClosure
  rw [he]
  exact Submodule.mem_top

def smoothLocalRep (v : Place) : Representation ℂ (Mat v) (orbitSpace v) where
  toFun g :=
    { toFun := fun x => ⟨primeAction v g x.val,orbit_stable g x.property⟩
      map_add' := fun x y => Subtype.ext (map_add (primeAction v g) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (primeAction v g) c x.val) }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change primeAction v 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change primeAction v (g*h) x.val = primeAction v g (primeAction v h x.val)
    rw [map_mul]
    rfl

end
end Level23.Adelic.Principal
