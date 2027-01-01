module
public import Level23.CellArtArch
public import Level23.CellTwistSimple

/-! Any irreducible Artin representation admits a single compatible
geometric model for all nonnegative arithmetic cyclotomic powers.
The conclusion concerns representations and local data, without assuming
the existence of any automorphic lift. -/
@[expose] public section
open NumberField Module Level23.Artin Level23.ArtinMotive.Geometry Polynomial
open scoped Classical ComplexConjugate
namespace Level23.LineB.Tate
noncomputable section

open Corner
local notation "Qbar" => AlgebraicClosure ℚ

variable (F E : IntermediateField ℚ Qbar) [NumberField F] [NumberField E] [IsGalois ℚ F]
  {Y : Type*} [Fintype Y] [DecidableEq Y] {σ : Gal(F/ℚ) →* Equiv.Perm Y}
  (P : Piece σ E)

structure CompatiblePowers : Prop where
  untwisted : P.Compatible
  irreducible : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : E →+* AlgebraicClosure ℚ_[ℓ]) (j : ℕ),
      (adic F P j ℓ ι).IsIrreducible ∧ finrank (AlgebraicClosure ℚ_[ℓ]) (P.extend ι).image = P.degree
  finite : ∀ (p : Nat.Primes) (j : ℕ), AtAbsolutePrime F P j p (eulerPolynomial F P j p) ∧
      ∀ D, AtAbsolutePrime F P j p D → D = eulerPolynomial F P j p
  conductor : ∀ (u : E →+* ℂ) (N j : ℕ),
    HasConductor F P j N ↔ IsArtinConductor (P.extend u).rep N
  infinity : ∃ a b : ℕ, a+b = P.degree ∧ ∀ v : Qbar →ₐ[ℚ] ℂ,
      ∃ c : Absolute, (∀ x, v (c x) = conj (v x)) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime]
          (ι : E →+* AlgebraicClosure ℚ_[ℓ]) (j : ℕ),
          (adic F P j ℓ ι c).charpoly.reverse =
            (1 - C ((-1)^j) * X)^a * (1 + C ((-1)^j) * X)^b

theorem compatible_powers (h : (P.extend (algebraMap E Qbar)).Simple) :
    CompatiblePowers F E P := by
  refine ⟨P.compatible,?_,?_,fun u N j => conductor_equiv F P j u N,real_twist F P⟩
  · intro l _ ι j
    refine ⟨?_,P.rank_extend ι⟩
    exact (twist_irreducible_iff _ _ _ (quotient_surj F)).mpr
      ((P.extend ι).irreducible.mpr (P.absolute E h ι))
  intro p j
  have ht := at_absolute F P j p
  exact ⟨ht,fun D hD => (euler_unique F P j p).unique hD ht⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (ρ : Representation K Absolute V)

theorem artin_tate [CharZero K] [IsAlgClosed K] [ρ.IsIrreducible] [Nontrivial V]
    [TopologicalSpace (End K V)] [T1Space (End K V)]
    (hc : Continuous ρ) (hf : (Set.range ρ).Finite) :
    ∃ (F : IntermediateField ℚ Qbar) (_ : NumberField F) (_ : IsGalois ℚ F),
      F.fixingSubgroup = ρ.toHomUnits.ker ∧
      ∃ (E : IntermediateField ℚ Qbar) (_ : NumberField E)
        (P : Piece (geometricAction F) E) (i : E →+* K),
        Nonempty (ρ.Equiv (((P.onQuotient F).extend i).rep.comp (quotientMap F))) ∧
        (P.extend (algebraMap E Qbar)).Simple ∧
        (∃! c : Orbit (geometricAction F) → E, realize (geometricAction F) c = P.p) ∧
        finrank K V = P.degree ∧ CompatiblePowers F E (P.onQuotient F) := by
  obtain ⟨F,hF,hg,hk,E,hE,P,i,he,hp,hq,ho,hr,_⟩ := artin_compatible ρ hc hf
  exact ⟨F,hF,hg,hk,E,hE,P,i,he,hp,ho,hr,compatible_powers F E _ hq⟩

end
end Level23.LineB.Tate
