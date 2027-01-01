module
public import Level23.SplBridgeQuotient
public import Level23.SplBridgeNumberField
public import Level23.SplBridgeSwan
public import Level23.SplBridgeArch

/-! Any irreducible continuous finite-image representation of Gℚ is
geometric in degree zero and comes from a number-field projector whose
realizations have compatible arithmetic data at every place. -/
@[expose] public section
open NumberField Module Level23.Artin Level23.ArtinMotive.Geometry
open scoped Classical ComplexConjugate
namespace Level23.LineB.Corner
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

namespace Piece
variable {X k L : Type*} [Field k] [CharZero k] [Fintype X] [DecidableEq X]
  [Field L] [NumberField L] [IsGalois ℚ L] {σ : Gal(L/ℚ) →* Equiv.Perm X}
  (P : Piece σ k)

/-- All quantities use the chosen finite Galois quotient L/ℚ. No
integrality assertion about the rational Artin exponent is needed. -/
structure Compatible : Prop where
  local_uniform : ∀ (K : Type) [Field K] [CharZero K] (ι : k →+* K),
    ∀ (p : Nat.Primes) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p.val : ℤ)})],
    ∀ g : Gal(L/ℚ), IsArithFrobAt ℤ g Q →
    ∃ h : ∀ x ∈ (P.extend ι).fixed (Q.inertia _),
        (P.extend ι).rep g x ∈ (P.extend ι).fixed (Q.inertia _),
      Local.factor (P.extend ι).rep (Q.inertia _) g h = (P.localEuler p).map ι
  ramification : ∀ (K : Type) [Field K] [CharZero K] (ι : k →+* K) (Q : Ideal (𝓞 L))
    [Q.IsMaximal], (Function.support (P.swanTerm Q)).Finite ∧
      (∀ j, (P.extend ι).defect (lowerRamification Q j) = P.defect (lowerRamification Q j)) ∧
      (P.extend ι).exponent Q = P.exponent Q
  conductor : ∀ (ι j : k →+* ℂ) (N : ℕ),
    IsArtinConductor (P.extend ι).rep N ↔ IsArtinConductor (P.extend j).rep N
  arch : ∃ a b : ℕ, a+b = P.degree ∧
      ∀ u : L →ₐ[ℚ] ℂ, ∃ d : Gal(L/ℚ), (∀ x, u (d x) = conj (u x)) ∧
        ∀ (K : Type) [Field K] [CharZero K] (ι : k →+* K),
          ((P.extend ι).rep d).charpoly =
            (Polynomial.X-1)^a * (Polynomial.X+1)^b

theorem compatible : P.Compatible :=
  ⟨fun _ _ _ i p Q _ _ => P.all_lifts i p Q,
    fun _ _ _ i Q _ => ⟨P.finite_support Q,fun _ => P.defect_extend _ i,P.exponent_extend Q i⟩,
    fun i j N => (P.conductor_iff i N).trans (P.conductor_iff j N).symm,P.all_parities⟩

end Piece

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (ρ : Representation K Absolute V)

/-- The finite quotient is the Galois group of the fixed field of the
kernel. An embedding of the number field of coefficients into K recovers
the given representation. -/
def HasCompatibleModel : Prop :=
  ∃ (F : IntermediateField ℚ Qbar) (_ : NumberField F) (_ : IsGalois ℚ F),
    F.fixingSubgroup = ρ.toHomUnits.ker ∧
    ∃ (E : IntermediateField ℚ Qbar) (_ : NumberField E)
      (P : Piece (geometricAction F) E) (i : E →+* K),
      Nonempty (ρ.Equiv (((P.onQuotient F).extend i).rep.comp (quotientMap F))) ∧
      (P.extend (algebraMap E Qbar)).Simple ∧
      ((P.onQuotient F).extend (algebraMap E Qbar)).Simple ∧
      (∃! c : Orbit (geometricAction F) → E, realize (geometricAction F) c = P.p) ∧
      finrank K V = P.degree ∧ (P.onQuotient F).Compatible

theorem artin_compatible [CharZero K] [IsAlgClosed K] [ρ.IsIrreducible] [Nontrivial V]
    [TopologicalSpace (End K V)] [T1Space (End K V)]
    (hc : Continuous ρ) (hf : (Set.range ρ).Finite) : HasCompatibleModel ρ := by
  obtain ⟨F,hF,hg,hk,E,hE,P,i,he,hp,ho,hr,_⟩ := artin_descent ρ hc hf
  refine ⟨F,hF,hg,hk,E,hE,P,i,?_,hp,?_,ho,hr,(P.onQuotient F).compatible⟩
  · rw [P.quotient_extend,(P.extend i).quotient_rep]
    exact he
  rw [P.quotient_extend,Piece.quotient_simple]
  exact hp

end
end Level23.LineB.Corner
