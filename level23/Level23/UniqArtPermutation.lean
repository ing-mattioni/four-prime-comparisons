module
public import Level23.UniqArtMatch

/-! Any simple subobject of a finite permutation space split by L.
We keep both the distinguished rational representative on the regular
space and a projector cutting out the given subobject on the original set. -/
@[expose] public section
open scoped Classical TensorProduct
namespace Level23.Artin.CubicFamily.Split.ArtinExtension
noncomputable section
open ArtinMotive Representation Reciprocity Adelic.Uniform LineB.Corner
local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} {k X : Type} [Field k] [CharZero k] {σ : Absolute →* Equiv.Perm X}
    (U : Subrepresentation (hZero k σ))

omit [CharZero k] in
theorem set_kernel (hk : (Geom.restrict m).ker ≤ σ.ker) :
    (Geom.restrict m).ker ≤ U.toRepresentation.ker := by
  intro c hc
  change U.toRepresentation c = 1
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change f.val (σ c⁻¹ x) = f.val x
  rw [map_inv,MonoidHom.mem_ker.mp (hk hc),inv_one]
  rfl

variable [Fintype X]

def OnImage (W : Subrepresentation (hZero ℂ σ)) (M : Factors) (π : Partner m) : Prop :=
  ∃! R : Representation ℂ Gal(L m/ℚ) W.toSubmodule,
    W.toRepresentation = R.comp (Geom.restrict m) ∧
    Geom.ArithmeticData R M π.conductor π.parities.1 π.parities.2

theorem on_image {d : Kind} {M : Factors} {π : Partner m}
    (a : Corresponds U.toRepresentation d M π) (ι : k →+* ℂ) :
    OnImage (changeCoeffs U ι) M π := by
  let _ := ι.toAlgebra
  obtain ⟨R,⟨he,hR⟩,_⟩ := a.arithmetic
  have e := (scalarEquiv ℂ U).symm
  rw [he] at e
  exact Geom.descended_data (S := extend ℂ R) e (hR ι)

theorem scalar_simple {d : Kind} {M : Factors} {π : Partner m}
    (a : Corresponds U.toRepresentation d M π) {F : Type} [Field F] [CharZero F] (ι : k →+* F) :
    (changeCoeffs U ι).toRepresentation.IsIrreducible ∧
    Module.finrank F (changeCoeffs U ι).toSubmodule = π.degree := by
  let _ := ι.toAlgebra
  have e := scalarEquiv F U
  obtain ⟨hs,hd⟩ := a.simple F ι
  exact ⟨(CubicProjector.equiv_simple e).mp hs,e.toLinearEquiv.finrank_eq.symm.trans hd⟩

structure PermutationMatch (d : Kind) (M : Factors) (π : Partner m) : Prop where
  abstract : Corresponds U.toRepresentation d M π
  projected : ∃ T : Piece σ k, T.Simple ∧ T.part = U ∧
    (∃! c : Orbit σ → k, LineB.Corner.realize σ c = T.p) ∧
    (∀ (F : Type) [Field F] [CharZero F] (ι : k →+* F),
      (T.extend ι).Simple ∧ Module.finrank F (T.extend ι).image = π.degree) ∧
    ∀ ι : k →+* ℂ, OnImage (T.extend ι).part M π
  arithmetic : ∀ ι : k →+* ℂ, OnImage (changeCoeffs U ι) M π

theorem permutation (h : System m) (J : Inducing h.datum)
    (hk : (Geom.restrict m).ker ≤ U.toRepresentation.ker)
    (hs : U.toRepresentation.IsIrreducible) :
    ∃! d : Kind, PermutationMatch U d (artinFactors m (d.slot Qbar)) (partner h J (d.slot Qbar)) := by
  obtain ⟨d,a,hu⟩ := reciprocity h J _ hk hs
  obtain ⟨P,hP,hp⟩ := primitive_realization U hs
  refine ⟨d,⟨a,⟨P,hp,hP,full _ _ P.equivariant,?_,?_⟩,on_image U a⟩,fun e b => hu e b.abstract⟩
  · intro F _ _ ι
    rw [← Piece.irreducible,Piece.rep,Piece.image,← Piece.extend_part,hP]
    exact scalar_simple U a ι
  intro ι
  rw [← Piece.extend_part,hP]
  exact on_image U a ι

variable (W : Subrepresentation (hZero Qbar σ))

def DescendedProjector (M : Factors) (π : Partner m) : Prop :=
  ∃ (B : IntermediateField ℚ Qbar) (_ : NumberField B) (Q : Piece σ B),
    (Q.extend (algebraMap B Qbar)).part = W ∧ Q.Simple ∧
    (∃! c : Orbit σ → B, LineB.Corner.realize σ c = Q.p) ∧
    (∀ (F : Type) [Field F] [CharZero F] (ι : B →+* F),
      (Q.extend ι).Simple ∧ Module.finrank F (Q.extend ι).image = π.degree) ∧
    ∀ ι : B →+* ℂ, OnImage (Q.extend ι).part M π

theorem descent {d : Kind} {M : Factors} {π : Partner m}
    (a : PermutationMatch W d M π) : DescendedProjector W M π := by
  obtain ⟨P,hp,hw,_,_,ha⟩ := a.projected
  obtain ⟨B,hB,Q,rfl⟩ := P.over_number_field
  have hd : Module.finrank B Q.image = π.degree := by
    rw [← Q.rank_extend (algebraMap B Qbar),Piece.image,hw]
    exact a.abstract.rank
  refine ⟨B,hB,Q,hw,?_,full _ _ Q.equivariant,?_,?_⟩
  · have hh := Q.absolute B hp (RingHom.id B)
    have he : Q.extend (RingHom.id B) = Q := Piece.ext rfl
    rwa [he] at hh
  · intro F _ _ ι
    exact ⟨Q.absolute B hp ι,(Q.rank_extend ι).trans hd⟩
  intro ι
  let _ := ι.toAlgebra
  let j := (IsAlgClosed.lift : Qbar →ₐ[B] ℂ)
  have he : j.toRingHom.comp (algebraMap B Qbar) = ι := by ext x; exact j.commutes x
  have hh := ha j.toRingHom
  rwa [Piece.tower,he] at hh

theorem finite_set (h : System m) (J : Inducing h.datum)
    (hk : (Geom.restrict m).ker ≤ σ.ker) (hs : W.toRepresentation.IsIrreducible) :
    ∃! d : Kind,
      PermutationMatch W d (artinFactors m (d.slot Qbar)) (partner h J (d.slot Qbar)) ∧
      DescendedProjector W (artinFactors m (d.slot Qbar)) (partner h J (d.slot Qbar)) := by
  obtain ⟨d,a,hu⟩ := permutation W h J (set_kernel W hk) hs
  exact ⟨d,⟨a,descent W a⟩,fun t ht => hu t ht.1⟩

end
end Level23.Artin.CubicFamily.Split.ArtinExtension
