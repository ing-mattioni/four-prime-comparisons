import FamilyReciprocity
import Level23.UniTheorem

/-! No transfer, automorphy, irreducibility, unitarity, or local
matching hypothesis remains. All parameters and all finite places. -/
open NumberField IsDedekindDomain Level23.Adelic Level23.Adelic.Uniform
open Level23.Adelic.Principal (LocalChar charEuler)
namespace Level23.Artin.CubicFamily

theorem automorphic_family (m : Parameter) :
    AutomorphicReciprocity (family_system m) :=
  (family_system m).automorphic

theorem unitary_irreducible (m : Parameter) : (family_system m).model.Irreducible :=
  (automorphic_family m).unitary.simple

theorem local_classification (m : Parameter) (v : Place) (χ ψ : LocalChar v) :
    letI : Fact (prime v).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
    (family_system m).model.HasModel v χ ψ ↔
      (∀ t, χ t * ψ t = (family_system m).datum.localω v t) ∧
        charEuler χ * charEuler ψ =
          (explicitEuler m (disc m) (prime v)).map (Int.castRingHom ℂ) :=
  (automorphic_family m).classification v χ ψ

theorem uniform120 :
    (∀ m : Parameter, AutomorphicReciprocity (family_system m)) ∧
    ∃ f : ℕ → Parameter, StrictMono (fun i => level (f i)) ∧
      (∀ i, (family_system (f i)).model.Irreducible) ∧
      ∀ i j, i ≠ j → Disjoint (family_system (f i)) (family_system (f j)) :=
  ⟨automorphic_family,infinite_disjoint family_system⟩

end Level23.Artin.CubicFamily
