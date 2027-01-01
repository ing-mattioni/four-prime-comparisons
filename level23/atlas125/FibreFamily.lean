import ProjectiveFamily
import Level23.CellFibre
import Level23.CellPurity

/-! Agreement of the full Galois action with the geometric point counts
and the analytic factors. Arithmetic Frobenius throughout. -/
open Level23.Artin Level23.Adelic.Uniform Level23.Cell Level23.LineB
open Level23.Reciprocity NumberField Filter Topology
open scoped Classical
namespace Level23.Artin.CubicFamily
open Split Split.ArtinExtension
local notation "Qbar" => AlgebraicClosure ℚ

theorem all_places125 (m : Parameter) (r : ℕ) :
    ProjectiveZeta (L m) r (cells r (splittingFactors m))
       (shifts r (splittingZeta m)) (shifts r (splittingCompleted m)) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ),
      LocalMatch (projectiveModel m ℓ r) σ ℓ (cells r (splittingFactors m)) :=
  ⟨(zeta125 m r).2.2,fun ℓ _ => full_match (family_system m)
    (reference (family_system m).datum) ℓ r⟩

theorem point_determinant125 (m : Parameter) (ℓ r : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ)
    (p : Nat.Primes) (hne : p.val ≠ ℓ)
    (Q : Ideal (𝓞 Qbar)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p.val : ℤ)})]
    (g : Absolute) (hg : IsArithFrobAt ℤ g Q) :
    ∃ ht : ∀ x ∈ Local.inv (projectiveModel m ℓ r) (Q.inertia Absolute),
      projectiveModel m ℓ r g x ∈ Local.inv (projectiveModel m ℓ r) (Q.inertia Absolute),
      Projective.localZeta (General.pointCount (L m) p r) *
        ((Local.factor (projectiveModel m ℓ r) (Q.inertia Absolute) g ht).map σ : PowerSeries ℂ) = 1 :=
  from_points (family_system m) (reference (family_system m).datum) ℓ r σ p hne Q g hg

theorem pure125 (m : Parameter) (ℓ r : ℕ) [Fact ℓ.Prime]
    (W : Subrepresentation (projectiveModel m ℓ r)) (hs : W.toRepresentation.IsIrreducible) :
    ∃! j : Fin (r+1), Supported W j ∧
      (∃! d : Kind, TwistMatch W.toRepresentation d (artinFactors m (d.slot Qbar))
        (partner (family_system m) (reference (family_system m).datum) (d.slot Qbar)) ℓ j.val) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], p ≠ ℓ →
      ∀ Q : Ideal (𝓞 Qbar), ∀ [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})],
      ∀ g : Absolute, IsArithFrobAt ℤ g Q →
      ∀ α : PadicAlgCl ℓ, (∃ x ∈ Local.inv W.toRepresentation (Q.inertia Absolute),
        x ≠ 0 ∧ W.toRepresentation g x = α • x) →
      ∀ σ : PadicAlgCl ℓ →+* ℂ, ‖σ α‖ = (p : ℝ)^j.val := by
  obtain ⟨j,⟨hj,ht⟩,hu⟩ := projective125 m ℓ r W hs
  exact ⟨j,⟨hj,ht,fun _ _ hp Q _ _ _ hg _ => projective_purity W hj hp Q hg⟩,
    fun j' hj' => hu j' ⟨hj'.1,hj'.2.1⟩⟩

end Level23.Artin.CubicFamily
