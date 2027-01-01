import FibreFamily
import Level23.CellDirectTrace

/-! All extension degrees, all rational primes using any ℓ ≠ p.
The trace is on the invariants of the *absolute* inertia group. -/
open Level23.Artin Level23.Cell Level23.LineB NumberField
open scoped Classical
namespace Level23.Artin.CubicFamily
local notation "Qbar" => AlgebraicClosure ℚ

theorem point_trace125 (m : Parameter) (ℓ r : ℕ) [Fact ℓ.Prime] (p : Nat.Primes)
    (hne : p.val ≠ ℓ) (Q : Ideal (𝓞 Qbar)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p.val : ℤ)})]
    (g : Absolute) (hg : IsArithFrobAt ℤ g Q) :
    ∃ ht : ∀ x ∈ Local.inv (projectiveModel m ℓ r) (Q.inertia Absolute),
      projectiveModel m ℓ r g x ∈ Local.inv (projectiveModel m ℓ r) (Q.inertia Absolute),
    ∀ n : ℕ, 0 < n →
      LinearMap.trace (PadicAlgCl ℓ) _ (((projectiveModel m ℓ r g).restrict ht)^n) =
        (General.pointCount (L m) p r n : PadicAlgCl ℓ) := by
  obtain ⟨σ,_⟩ := exists_padicAlgCl_equiv ℓ (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl ℓ))
  obtain ⟨ht,he⟩ := point_determinant125 m ℓ r σ.toRingHom p hne Q g hg
  refine ⟨ht,fun n hn => ?_⟩
  apply σ.injective
  rw [map_natCast]
  exact Projective.trace_formula (V := ↥(Local.inv (projectiveModel m ℓ r) (Q.inertia Absolute)))
    ((projectiveModel m ℓ r g).restrict ht) σ.toRingHom _ he n hn

end Level23.Artin.CubicFamily
