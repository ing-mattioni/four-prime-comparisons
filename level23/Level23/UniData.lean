module
public import Level23.FamTheorem
public import Level23.FamConstantFaithful

/-! The global data of a normalized weight-one eigenform of squarefree level. -/
@[expose] public section
open NumberField UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
namespace Level23.Adelic.Uniform
noncomputable section

structure Datum where
  N : ℕ
  positive : 0 < N
  squarefree : Squarefree N
  form : LevelN.Form N
  χ : DirichletCharacter ℂ N
  ω : IdeleClassGroup ℤ ℚ →ₜ* ℂ
  props : letI : NeZero N := ⟨positive.ne'⟩
          LevelN.LiftProperties form χ ω
  ramified : LevelN.RamifiedProperties N ω
  character : LevelN.HasCharacter form χ
  normalized : (qExpansion 1 form).coeff 1 = 1
  a : ℕ → ℂ
  hecke : ∀ p : ℕ, p.Prime → ∀ z : ℍ,
    χ p * form (ofComplex (p * z)) +
      (∑ j ∈ Finset.range p, form (ofComplex (((z : ℂ) + j) / p))) / p = a p * form z
  bad_value : ∀ p : ℕ, p.Prime → p ∣ N → a p = 1
  roots : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ r : ℂ, ‖r‖ = 1 ∧ r + χ p / r = a p

instance (D : Datum) : NeZero D.N := ⟨D.positive.ne'⟩
abbrev Datum.lift (D : Datum) := LevelN.lift D.form

end
end Level23.Adelic.Uniform
