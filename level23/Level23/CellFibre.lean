module
public import Level23.CellDirectGraded
public import Level23.CellRegular
public import Level23.CellGlobal
public import Level23.CellUnified

/-! The whole graded action has the denominator defined by counting
points. Inertia invariants are taken on the whole absolute representation. -/
@[expose] public section
open NumberField Module
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split LineB LineB.Tate Adelic.Uniform

local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} (h : System m) (J : Inducing h.datum)
    (ℓ r : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ)

include h J

theorem full_match :
    LocalMatch (projectiveModel m ℓ r) σ ℓ (cells r (splittingFactors m)) :=
  graded_cells (H m (PadicAlgCl ℓ)) ℓ r (padicMap ℓ) σ (splittingFactors m)
    (fun j => regular_match h J ℓ j σ)

theorem from_points (p : Nat.Primes) (hne : p.val ≠ ℓ)
    (Q : Ideal (𝓞 Qbar)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p.val : ℤ)})]
    (g : Absolute) (hg : IsArithFrobAt ℤ g Q) :
    ∃ ht : ∀ x ∈ Local.inv (projectiveModel m ℓ r) (Q.inertia Absolute),
      projectiveModel m ℓ r g x ∈ Local.inv (projectiveModel m ℓ r) (Q.inertia Absolute),
      Projective.localZeta (General.pointCount (L m) p r) *
        ((Local.factor (projectiveModel m ℓ r) (Q.inertia Absolute) g ht).map σ : PowerSeries ℂ)
          = 1 := by
  obtain ⟨ht,he⟩ := (full_match h J ℓ r σ p hne Q).2 g hg
  exact ⟨ht,((normal_closure_zeta h r).from_counts p _).mpr he⟩

end
end Level23.Cell
