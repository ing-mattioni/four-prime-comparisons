module
public import Level23.SplPartner

/-! Transporting conductors and Frobenius determinants to the actual
subspaces. The same choice of projector and automorphic representation
works before all embeddings. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open ArtinMotive Reciprocity Adelic.Uniform
local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} (h : System m) (J : Inducing h.datum)

def Fibre (U : Sub m ℂ) (M : Factors) (π : Partner m) : Prop :=
  ∃! R : Representation ℂ Gal(L m/ℚ) U.toSubmodule,
    U.toRepresentation = R.comp (Geom.restrict m) ∧
    Geom.ArithmeticData R M π.conductor π.parities.1 π.parities.2

theorem alt_is_sign (m : Parameter) : alt m ℂ = (signRep m).comp (Geom.restrict m) := by
  apply MonoidHom.ext
  intro c
  apply LinearMap.ext
  intro x
  exact (sign_apply m (Geom.restrict m c) x).symm

theorem fibre (d : Shape ℂ) :
    Fibre (locus m d) (artinFactors m d) (partner h J d) := by
  cases d with
  | constants =>
    exact Geom.descended_data (S := Geom.trivialQuotient m)
      (constantEquiv m ℂ) (Geom.arithmetic_line m)
  | alternating =>
    have e := alternatingEquiv m ℂ
    rw [alt_is_sign] at e
    have ha : Geom.ArithmeticData (signRep m) (signFactors m)
        h.datum.heckeConductor 0 1 := by
      rw [Datum.heckeConductor_eq]
      exact arithmetic_sign m
    exact Geom.descended_data e ha
  | plane q =>
    have ha : Geom.ArithmeticData (rep m) (galoisFactors m)
        (Adelic.Uniform.conductor h.datum) 1 1 := by
      rw [Adelic.Uniform.conductor_eq]
      exact Geom.arithmetic_plane m
    exact Geom.descended_data (S := rep m) (graphEquiv m q) ha

theorem fibre_after {k : Type} [Field k] (ι : k →+* ℂ) (d : Shape k) :
    Fibre (locus m (d.extend ι)) (artinFactors m d) (partner h J d) := by
  have he : artinFactors m (d.extend ι) = artinFactors m d := by cases d <;> rfl
  rw [← he,← same_partner h J ι d]
  exact fibre h J _

theorem all_fibres (d : Shape Qbar) (ι : Qbar →+* ℂ) :
    Fibre (changeCoeffs (locus m d) ι) (artinFactors m d) (partner h J d) := by
  rw [change_locus]
  exact fibre_after h J ι d

open LineB.Corner in
def Descends (T : Cycle m Qbar) (M : Factors) (π : Partner m) : Prop :=
  ∃ (B : IntermediateField ℚ Qbar) (_ : NumberField B) (Q : Cycle m B),
    Q.extend (algebraMap B Qbar) = T ∧ Q.Simple ∧
    (∃! c : Orbit (gal m) → B, LineB.Corner.realize (gal m) c = Q.p) ∧
    (∀ i : B →+* ℂ, Realization (L m) (Q.extend i) π.degree ∧
      Fibre (Q.extend i).part M π) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (B →+* AlgebraicClosure ℚ_[ℓ]) ∧
      ∀ i : B →+* AlgebraicClosure ℚ_[ℓ], Realization (L m) (Q.extend i) π.degree

open LineB.Corner in
theorem descent {T : Cycle m Qbar} {M : Factors} {π : Partner m}
    (ht : T.Simple) (hr : Module.finrank Qbar T.image = π.degree)
    (hf : ∀ ι : Qbar →+* ℂ, Fibre (changeCoeffs T.part ι) M π) :
    Descends T M π := by
  obtain ⟨B,hB,Q,hQ⟩ := T.over_number_field
  have hq : (Q.extend (algebraMap B Qbar)).Simple := hQ.symm ▸ ht
  have hd : Module.finrank B Q.image = π.degree :=
    (Q.rank_extend (algebraMap B Qbar)).symm.trans (by rw [hQ,hr])
  refine ⟨B,hB,Q,hQ,?_,full _ _ Q.equivariant,?_,?_⟩
  · have hh := Q.absolute B hq (RingHom.id B)
    have he : Q.extend (RingHom.id B) = Q := Piece.ext rfl
    rwa [he] at hh
  · intro i
    refine ⟨hd ▸ realization_all (L m) B Q hq i,?_⟩
    let := i.toAlgebra
    let j := (IsAlgClosed.lift : Qbar →ₐ[B] ℂ)
    have he : j.toRingHom.comp (algebraMap B Qbar) = i := by ext x; exact j.commutes x
    have hh := hf j.toRingHom
    rw [← hQ,Piece.extend_part,Piece.tower,he] at hh
    exact hh
  · intro ℓ _
    exact ⟨⟨(IsAlgClosed.lift : B →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ]).toRingHom⟩,
      fun i => hd ▸ realization_all (L m) B Q hq i⟩

end
end Level23.Artin.CubicFamily.Split
