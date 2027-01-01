import FamilyTransfer
import Level23.FamTheorem

/-! No class-field or local compatibility premise remains in these statements. -/
namespace Level23.Artin.CubicFamily

theorem theta_reciprocity (m : Parameter) : ThetaReciprocity m :=
  (family_system m).reciprocity

theorem infinite_reciprocity : InfiniteFamily :=
  infinite_of_systems family_system

theorem family119 : (∀ m : Parameter, ThetaReciprocity m) ∧ InfiniteFamily :=
  ⟨theta_reciprocity,infinite_reciprocity⟩

end Level23.Artin.CubicFamily
