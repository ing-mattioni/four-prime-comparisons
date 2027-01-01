module
public import Level23.CubicInduction
public import Level23.Monomial

/-! Induction from the index-two subgroup of the discriminant field,
both for the splitting field and for the absolute Galois group. -/
@[expose] public section
open Representation Level23.Monomial
namespace Level23.Artin.CubicInduction
noncomputable section

def finiteInduced : (ind H.subtype (line chi)).Equiv rho :=
  orbitEquiv chi rho v hv r (fun g => (hr g).exists) b hb

def absoluteInduced : (ind Habs.subtype (line chiAbs)).Equiv absoluteRho :=
  orbitEquiv chiAbs absoluteRho v hvAbs rAbs (fun g => (hrAbs g).exists) b hbAbs

theorem absolute_induction :
    ∃ ψ : Habs →* ℂ, orderOf ψ = 3 ∧ Nonempty ((ind Habs.subtype (line ψ)).Equiv absoluteRho) :=
  ⟨chiAbs, order_chiAbs, ⟨absoluteInduced⟩⟩

end
end Level23.Artin.CubicInduction
