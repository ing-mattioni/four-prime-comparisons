module
public import Level23.GeoBridgeDescent

/-! A single number field suffices for a finite degree-zero correspondence.
Simplicity over the algebraic numbers implies simplicity for every embedding
of that field into an algebraically closed characteristic-zero field. -/
@[expose] public section
open Level23.ArtinMotive
namespace Level23.LineB.Corner
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable {G X k K : Type*} [Group G] [Field k] [Field K]
  [Fintype X] [DecidableEq X] {σ : G →* Equiv.Perm X}

namespace Piece

@[ext] theorem ext {P Q : Piece σ k} (h : P.p = Q.p) : P = Q := by
  cases P; cases Q; congr

theorem tower {L : Type*} [Field L] (P : Piece σ k) (i : k →+* K) (j : K →+* L) :
    (P.extend i).extend j = P.extend (j.comp i) := Piece.ext rfl

theorem over_number_field (P : Piece σ Qbar) :
    ∃ (E : IntermediateField ℚ Qbar) (_ : NumberField E) (Q : Piece σ E),
      Q.extend (algebraMap E Qbar) = P := by
  let S := Set.range (fun t : X × X => P.p t.1 t.2)
  let E := IntermediateField.adjoin ℚ S
  let _ : Finite S := Set.finite_range _
  let _ : NumberField E := { to_finiteDimensional := by unfold E; infer_instance }
  let q : Matrix X X E := Matrix.of fun x y =>
    ⟨P.p x y,IntermediateField.subset_adjoin ℚ S (show P.p x y ∈ S from ⟨(x,y),rfl⟩)⟩
  let i := algebraMap E Qbar
  have he : i.mapMatrix q = P.p := rfl
  have inj : Function.Injective (i.mapMatrix : Matrix X X E →+* Matrix X X Qbar) :=
    Matrix.map_injective i.injective
  have hq : IsIdempotentElem q := inj (by rw [map_mul,he,P.idem.eq])
  have hc (g : G) : Commute q (action σ E g) := by
    apply inj
    rw [map_mul,map_mul,he,action_extend,(P.equivariant g).eq]
  exact ⟨E,inferInstance,⟨q,hq,hc⟩,Piece.ext he⟩

theorem arbitrary_embedding (E : IntermediateField ℚ Qbar) (Q : Piece σ E)
    (h : (Q.extend (algebraMap E Qbar)).Simple) [IsAlgClosed K] (i : E →+* K) :
    (Q.extend i).Simple := by
  let _ := i.toAlgebra
  let _ : Algebra.IsAlgebraic E Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let j := (IsAlgClosed.lift : Qbar →ₐ[E] K)
  have he : j.toRingHom.comp (algebraMap E Qbar) = i := by
    ext x
    exact j.commutes x
  have h' := ((Q.extend (algebraMap E Qbar)).simple_iff_extend j.toRingHom).mpr h
  rwa [tower,he] at h'

theorem absolute (E : IntermediateField ℚ Qbar) (Q : Piece σ E)
    (h : (Q.extend (algebraMap E Qbar)).Simple) (i : E →+* K) :
    (Q.extend i).Simple := by
  let j := algebraMap K (AlgebraicClosure K)
  have ha := arbitrary_embedding E Q h (j.comp i)
  rw [← tower] at ha
  have hh : (fun g => j.mapMatrix (action σ K g)) = action σ (AlgebraicClosure K) :=
    funext (action_extend σ j)
  apply reflect j (action σ K)
  rw [hh]
  exact ha

end Piece
end
end Level23.LineB.Corner
