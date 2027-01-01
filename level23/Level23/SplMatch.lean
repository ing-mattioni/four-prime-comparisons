module
public import Level23.SplRealizations

/-! A common automorphic representation for every realization of a
simple subobject, or for every primitive orbit projector, with no
multiplicity-free hypothesis on the ambient permutation module. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open ArtinMotive Reciprocity Adelic.Uniform LineB.Corner
local notation "Qbar" => AlgebraicClosure ℚ
abbrev SimpleSpace (m : Parameter) := Sub m Qbar

variable {m : Parameter}
structure Match (W : SimpleSpace m) (T : Cycle m Qbar) (M : Factors) (π : Partner m) : Prop where
  primitive : T.Simple
  image : T.part = W
  orbit : ∃! c : Orbit (gal m) → Qbar, LineB.Corner.realize (gal m) c = T.p
  rank : Module.finrank Qbar W.toSubmodule = π.degree
  simple : ∀ (k : Type) [Field k] [CharZero k] (ι : Qbar →+* k),
    (changeCoeffs W ι).toRepresentation.IsIrreducible ∧
    Module.finrank k (changeCoeffs W ι).toSubmodule = π.degree
  descent : Descends T M π
  arithmetic : ∀ ι : Qbar →+* ℂ, Fibre (changeCoeffs W ι) M π
  projected : ∀ ι : Qbar →+* ℂ, Fibre (T.extend ι).part M π
  automorphic : π.CuspidalUnitary
  finite : ∀ p, M.poly p = π.factors.poly p
  infinity : ∀ s, M.scale s = π.factors.scale s
  valid : M.Valid
  ordinary : ∀ h : M.Valid, M.ordinary h = π.Lfun
  completed : ∀ h : M.Valid, M.completed h = π.completed

variable (h : System m) (J : Inducing h.datum)

theorem match_locus (d : Shape Qbar) (T : Cycle m Qbar) (he : T.part = locus m d) :
    Match (locus m d) T (artinFactors m d) (partner h J d) := by
  let π := partner h J d
  have ht : T.Simple := T.irreducible.mp (by rw [Piece.rep,he]; exact locus_simple m d)
  have hr := (locus_rank m d).trans (same_degree h J d)
  have hr' : Module.finrank Qbar T.image = π.degree := by rw [Piece.image,he]; exact hr
  have hf := all_fibres h J d
  have hd := descent ht hr' (M := artinFactors m d) (π := π) (by rw [he]; exact hf)
  have hp (ι : Qbar →+* ℂ) : Fibre (T.extend ι).part (artinFactors m d) π := by
    rw [← T.extend_part,he]
    exact hf ι
  have ha := factors_eq h J d
  refine ⟨ht,he,full _ _ T.equivariant,hr,?_,hd,hf,hp,π.unitary,?_,?_,?_,?_,?_⟩
  · intro k _ _ ι
    rw [change_locus]
    exact ⟨locus_simple m _, (locus_rank m _).trans
      ((d.degree_extend ι).trans (same_degree h J d))⟩
  · rw [ha]; exact fun _ => rfl
  · rw [ha]; exact fun _ => rfl
  · rw [ha]; exact π.valid
  · rw [ha]; exact fun _ => rfl
  · rw [ha]; exact fun _ => rfl

theorem primitive (T : Cycle m Qbar) (hs : T.Simple) :
    ∃! d : Shape Qbar, T.part = locus m d ∧
      Match T.part T (artinFactors m d) (partner h J d) := by
  obtain ⟨d,hd,hu⟩ := (all_simple m T.part).mp (T.irreducible.mpr hs)
  exact ⟨d,⟨hd,by rw [hd]; exact match_locus h J d T hd⟩,fun _ e => hu _ e.1⟩

theorem every_summand (W : SimpleSpace m) (hs : W.toRepresentation.IsIrreducible) :
    ∃! d : Shape Qbar, W = locus m d ∧
      Match W (preferred m d) (artinFactors m d) (partner h J d) := by
  obtain ⟨d,rfl,hu⟩ := (all_simple m W).mp hs
  exact ⟨d,⟨rfl,match_locus h J _ _ (preferred_part m d)⟩,fun _ e => hu _ e.1⟩

end
end Level23.Artin.CubicFamily.Split
