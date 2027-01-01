import TateFamily
import Level23.CellUnified
import Level23.CellGlobal
import Level23.CellRecovery
import Level23.CellGradedSplit
import Level23.CellPolesInterior
import Level23.CellArtContinuous

/-! The Artin–Tate model, the point-counting Euler product and its
analytic continuation. No general identification with an étale cohomology
functor is asserted. All results are specialized to the verified family. -/
open Level23.Artin Level23.Adelic.Uniform Level23.Cell Level23.LineB
open Level23.Reciprocity NumberField Filter Topology
open scoped Classical
namespace Level23.Artin.CubicFamily
open Split Split.ArtinExtension
local notation "Qbar" => AlgebraicClosure ℚ

theorem graded125 (m : Parameter) {k V : Type} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (ρ : Representation k Absolute V)
    (hk : (Geom.restrict m).ker ≤ ρ.ker) (ℓ r : ℕ) [Fact ℓ.Prime]
    (i : ℤ_[ℓ] →+* k) (σ : k →+* ℂ) (W : Subrepresentation (graded ρ ℓ r i))
    (hs : W.toRepresentation.IsIrreducible) :
    ∃! j : Fin (r+1), Supported W j ∧ ∃! d : Kind,
      TwistMatch W.toRepresentation d (artinFactors m (d.slot Qbar))
        (partner (family_system m) (reference (family_system m).datum) (d.slot Qbar)) ℓ j.val :=
  graded_reciprocity ρ (family_system m) (reference (family_system m).datum) ℓ r i σ hk W hs

theorem projective125 (m : Parameter) (ℓ r : ℕ) [Fact ℓ.Prime]
    (W : Subrepresentation (projectiveModel m ℓ r)) (hs : W.toRepresentation.IsIrreducible) :
    ∃! j : Fin (r+1), Supported W j ∧ ∃! d : Kind,
      TwistMatch W.toRepresentation d (artinFactors m (d.slot Qbar))
        (partner (family_system m) (reference (family_system m).datum) (d.slot Qbar)) ℓ j.val :=
  projective_reciprocity (family_system m) (reference (family_system m).datum) ℓ r W hs

theorem zeta125 (m : Parameter) (r : ℕ) :
    ProjectiveZeta (E m) r (cells r (quadraticFactors m))
      (shifts r (riemannZeta * signL m)) (shifts r (completedRiemannZeta * signCompleted m)) ∧
    ProjectiveZeta (Geom.F m) r (cells r (fieldFactors m))
      (shifts r (fieldZeta m)) (shifts r (fieldCompleted m)) ∧
    ProjectiveZeta (L m) r (cells r (splittingFactors m))
      (shifts r (splittingZeta m)) (shifts r (splittingCompleted m)) :=
  ⟨resolvent_zeta r m,cubic_zeta (family_system m) r,normal_closure_zeta (family_system m) r⟩

theorem product125 (m : Parameter) :
    ∃ (π χ ψ : Partner m), π.CuspidalUnitary ∧ χ.CuspidalUnitary ∧ ψ.CuspidalUnitary ∧
      π.degree = 1 ∧ χ.degree = 1 ∧ ψ.degree = 2 ∧
      ∀ r : ℕ, factorization π χ ψ r (shifts r (splittingZeta m)) (shifts r (splittingCompleted m)) := by
  let h := family_system m
  let J := reference h.datum
  exact ⟨unit m,central h,standardModel h J,Partner.unitary _,Partner.unitary _,Partner.unitary _,
    rfl,rfl,rfl,fun r => automorphic h r J⟩

theorem poles125 (m : Parameter) (r : ℕ) :
    (∀ i : ℕ, meromorphicOrderAt (shifts r (splittingCompleted m)) i =
      if i = 0 ∨ i = r+1 then ((-1 : ℤ) : WithTop ℤ)
      else if i ≤ r then ((-2 : ℤ) : WithTop ℤ) else 0) ∧
    (∀ s : ℂ, (∀ i : ℕ, i ≤ r+1 → s ≠ i) →
      0 ≤ meromorphicOrderAt (shifts r (splittingCompleted m)) s) ∧
    outerResidue m r ≠ 0 ∧
    Tendsto (fun s : ℂ => s * shifts r (splittingCompleted m) s)
      (𝓝[≠] 0) (𝓝 (-outerResidue m r)) ∧
    Tendsto (fun s : ℂ => (s - (r+1)) * shifts r (splittingCompleted m) s)
      (𝓝[≠] ((r : ℂ)+1)) (𝓝 (outerResidue m r)) :=
  ⟨shifts_order (family_system m) r,shifts_regular (family_system m) r,
    outer_nonzero (family_system m) r,residue_left (family_system m) r,
    residue_right (family_system m) r⟩

theorem double_poles125 (m : Parameter) (a b : ℕ) :
    -(outerResidue m a * outerResidue m b) ≠ 0 ∧
    Tendsto (fun s : ℂ => (s-(a+1))^2 * shifts (a+1+b) (splittingCompleted m) s)
      (𝓝[≠] ((a:ℂ)+1)) (𝓝 (-(outerResidue m a * outerResidue m b))) :=
  interior_leading (family_system m) a b

end Level23.Artin.CubicFamily
