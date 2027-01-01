module
public import Level23.GeoWeight

/-! H⁰ of a finite permutation set cut by an absolutely primitive
correspondence, in the projected weight interface. The full part,
its matrix realization, and simplicity are constructed at each place. -/
@[expose] public section
open NumberField Matrix
open scoped Classical
namespace Level23.LineB.Weight
noncomputable section
open Corner ArtinMotive
attribute [local instance] Place.prime

variable {F E : Fld} {X : Type} [Fintype X] [DecidableEq X]
  {σ : Gal(Qb/F) →* Equiv.Perm X} (P : Piece σ E)

def ofPiece : Motive F E where
  X := {
    Coh := fun v => ModuleCat.of (PadicAlgCl v.ℓ) (X → PadicAlgCl v.ℓ)
    degree := fun _ d => if d = 0 then ⊤ else ⊥
  }
  m := 0
  π v := (P.extend v.j).op
  ρ v := hZero (PadicAlgCl v.ℓ) σ

theorem degree_image (v : Place E) :
    ((ofPiece P).X.degree v (0 - 2 * (ofPiece P).m)).map ((ofPiece P).π v) =
      (P.extend v.j).image := by
  change Submodule.map (P.extend v.j).op (if (0:ℤ) - 2 * 0 = 0 then ⊤ else ⊥) = _
  rw [ite_eq_left (by decide),Submodule.map_top]
  rfl

theorem part_exists (v : Place E) :
    ∃ R, (ofPiece P).IsPart v 0 (n := P.degree) R := by
  have he : P.degree = (P.extend v.j).degree := (P.rank_extend v.j).symm
  rw [he]
  refine ⟨(P.extend v.j).matrix,(P.extend v.j).embed,(P.extend v.j).injective,
    ?_,(P.extend v.j).matrix_equivariant⟩
  rw [degree_image]
  exact (P.extend v.j).range

theorem part_simple (hP : (P.extend (algebraMap E Qb)).Simple) (v : Place E) :
    SimplePart ((ofPiece P).ρ v)
      (((ofPiece P).X.degree v (0 - 2 * (ofPiece P).m)).map ((ofPiece P).π v)) := by
  rw [degree_image]
  exact (P.extend v.j).part_iff.mpr (P.absolute E hP v.j)

theorem part_irreducible (hP : (P.extend (algebraMap E Qb)).Simple)
    (v : Place E) {n : ℕ} (R : Gal(Qb/F) →* GL (Fin n) (PadicAlgCl v.ℓ))
    (hR : (ofPiece P).IsPart v 0 R) : IsIrreducible R ∧ n = P.degree := by
  obtain ⟨j,hj,hr,he⟩ := hR
  refine ⟨irreducible_of_part (part_simple P hP v) R j hj hr he,?_⟩
  have h := LinearMap.finrank_range_of_inj hj
  rw [hr,degree_image,Module.finrank_pi] at h
  simpa only [Fintype.card_fin] using h.symm.trans (P.rank_extend v.j)

end
end Level23.LineB.Weight
