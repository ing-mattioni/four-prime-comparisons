module
public import Level23.Rank127Reduction

/-! Any irreducible continuous finite-image representation of Gℚ, in
arbitrary rank, admits an algebraic model reducing its full tower
comparison to strong Artin at weight zero. No external library is
needed for the reduction. Actual automorphy requires the indicated
interpretation of the catalogue and a proof of the weight-zero input. -/
@[expose] public section
open NumberField Module Level23.Artin Level23.ArtinMotive.Geometry
open scoped Classical
namespace Level23.LineB.Rank127
noncomputable section

open Corner
local notation "Qbar" => AlgebraicClosure ℚ

variable (A : Catalogue)
  (F E : IntermediateField ℚ Qbar) [NumberField F] [NumberField E] [IsGalois ℚ F]
  {Y : Type} [Fintype Y] [DecidableEq Y] {σ : Gal(F/ℚ) →* Equiv.Perm Y}
  (P : Piece σ E)

structure Reduction (a b : ℕ) : Prop where
  compatible : Tate.CompatiblePowers F E P
  parity : Parities F P a b
  test : ∀ (u : E →+* ℂ) (π : A.Object),
    Tower A F P u a b π ↔ WeightZero A (P.extend u).rep π
  conditional : StrongArtin A → ∀ u : E →+* ℂ, ∃ π, Tower A F P u a b π

theorem reduction (hs : (P.extend (algebraMap E Qbar)).Simple) :
    ∃ a b, Reduction A F E P a b := by
  obtain ⟨a,b,hp⟩ := parities_exist F P
  refine ⟨a,b,Tate.compatible_powers F E P hs,hp,fun u _ => tower_iff A F P u hp,?_⟩
  intro ha u
  have hi := (P.extend u).irreducible.mpr (P.absolute E hs u)
  obtain ⟨π,hz⟩ := ha F _ (P.extend u).rep hi
  exact ⟨π,tower A F P u hz hp⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (ρ : Representation K Absolute V)
  [CharZero K] [IsAlgClosed K] [ρ.IsIrreducible] [Nontrivial V]
  [TopologicalSpace (End K V)] [T1Space (End K V)]

theorem artin_tate (hc : Continuous ρ) (hf : (Set.range ρ).Finite) :
    ∃ (L : IntermediateField ℚ Qbar) (_ : NumberField L) (_ : IsGalois ℚ L),
      L.fixingSubgroup = ρ.toHomUnits.ker ∧
      ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k)
        (B : Piece (geometricAction L) k) (i : k →+* K),
        Nonempty (ρ.Equiv (((B.onQuotient L).extend i).rep.comp (quotientMap L))) ∧
        (B.extend (algebraMap k Qbar)).Simple ∧
        (∃! c : Orbit (geometricAction L) → k, realize (geometricAction L) c = B.p) ∧
        finrank K V = B.degree ∧
        ∃ a b, Reduction A L k (B.onQuotient L) a b := by
  obtain ⟨L,hL,hg,hk,k,hk',B,i,he,hp,hq,ho,hr,_⟩ := artin_compatible ρ hc hf
  exact ⟨L,hL,hg,hk,k,hk',B,i,he,hp,ho,hr,reduction A L k _ hq⟩

theorem from_strong_artin (ha : StrongArtin A) (hc : Continuous ρ) (hf : (Set.range ρ).Finite) :
    ∃ (L : IntermediateField ℚ Qbar) (_ : NumberField L) (_ : IsGalois ℚ L),
      L.fixingSubgroup = ρ.toHomUnits.ker ∧
      ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k)
        (B : Piece (geometricAction L) k) (i : k →+* K),
        Nonempty (ρ.Equiv (((B.onQuotient L).extend i).rep.comp (quotientMap L))) ∧
        Tate.CompatiblePowers L k (B.onQuotient L) ∧
        ∃ a b, a+b = finrank K V ∧ ∀ u : k →+* ℂ, ∃ π : A.Object,
          A.rank π = finrank K V ∧ Tower A L (B.onQuotient L) u a b π := by
  obtain ⟨L,hL,hg,hk,k,hk',B,i,he,_,_,hr,a,b,h⟩ := artin_tate A ρ hc hf
  refine ⟨L,hL,hg,hk,k,hk',B,i,he,h.compatible,a,b,h.parity.rank.trans hr.symm,?_⟩
  intro u
  obtain ⟨π,hπ⟩ := h.conditional ha u
  exact ⟨π,hπ.dim.trans hr.symm,hπ⟩

end
end Level23.LineB.Rank127
