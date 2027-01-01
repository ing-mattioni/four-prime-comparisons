import GeometricFamily
import Level23.SplTheorem
import Level23.SplTransfer

/-! No assumption of existence, automorphy, compatibility or meromorphic
continuation. All odd parameters and all simple subobjects, including
the non-rational lines in the plane multiplicity space. -/
open NumberField NumberField.Units Level23.Adelic.Uniform Level23.Reciprocity
open scoped Classical
namespace Level23.Artin.CubicFamily
open Split
local notation "Qbar" => AlgebraicClosure ℚ

theorem splitting122 (m : Parameter) : SplittingReciprocity (family_system m) :=
  Split.splitting (family_system m)

theorem splitting_h0_reciprocity (m : Parameter) (W : SimpleSpace m)
    (hs : W.toRepresentation.IsIrreducible) :
    ∃ (T : Cycle m Qbar) (M : Factors) (π : Partner m),
      Match W T M π ∧ (∀ ι : Qbar →+* ℂ, Fibre (ArtinMotive.changeCoeffs W ι) M π) ∧
      π.CuspidalUnitary ∧ Module.finrank Qbar W.toSubmodule = π.degree ∧
      ∃ v : M.Valid, M.ordinary v = π.Lfun ∧ M.completed v = π.completed := by
  obtain ⟨d,⟨_,a⟩,_⟩ := (splitting122 m).realization (reference (family_system m).datum) W hs
  exact ⟨_,_,_,a,a.arithmetic,a.automorphic,a.rank,⟨a.valid,a.ordinary _,a.completed _⟩⟩

theorem splitting_cycles (m : Parameter) (T : Cycle m Qbar) (hs : T.Simple) :
    ∃ (M : Factors) (π : Partner m), Match T.part T M π ∧
      ∀ ι : Qbar →+* ℂ, Fibre (T.extend ι).part M π := by
  obtain ⟨d,⟨_,a⟩,_⟩ := (splitting122 m).cycles (reference (family_system m).datum) T hs
  exact ⟨_,_,a,a.projected⟩

theorem all_planes (m : Parameter) :
    ∃ π : Partner m, π.CuspidalUnitary ∧ π.degree = 2 ∧
      ∀ q : Option Qbar, Match (locus m (.plane q)) (preferred m (.plane q)) (galoisFactors m) π := by
  let J := reference (family_system m).datum
  exact ⟨standardModel _ J, Partner.unitary _,rfl,fun q => (splitting122 m).occurrence J (.plane q)⟩

theorem splitting_dedekind_product (m : Parameter) :
    ∃ (χ π : Partner m), χ.CuspidalUnitary ∧ π.CuspidalUnitary ∧
      χ.degree = 1 ∧ π.degree = 2 ∧ ∀ s : ℂ, 1 < s.re →
        dedekindZeta (L m) s = riemannZeta s * χ.Lfun s * π.Lfun s ^ 2 ∧
        dedekindScale (L m) s * dedekindZeta (L m) s =
          completedRiemannZeta s * χ.completed s * π.completed s ^ 2 := by
  let J := reference (family_system m).datum
  exact ⟨central (family_system m),standardModel _ J,Partner.unitary _,Partner.unitary _,rfl,rfl,
    fun s hs => ⟨(splitting122 m).ordinary J s hs,(splitting122 m).completed J s hs⟩⟩

theorem splitting_class_numbers (m : Parameter) :
    regulator (L m) * classNumber (L m) =
      classNumber (E m) * (regulator (Geom.F m) * classNumber (Geom.F m))^2 :=
  class_number_relation (family_system m)

theorem subfield_reciprocity (m : Parameter) {B : Type} [Field B] [NumberField B]
    (j : B →ₐ[ℚ] L m) (W : SubfieldSpace B Qbar) (hs : W.toRepresentation.IsIrreducible) :
    ∃ (T : Cycle m Qbar) (M : Factors) (π : Partner m),
      SubfieldMatch j W T M π ∧ (∀ ι : Qbar →+* ℂ, SubfieldFibre W ι M π) ∧
      π.CuspidalUnitary ∧ Module.finrank Qbar W.toSubmodule = π.degree ∧
      ∃ v : M.Valid, M.ordinary v = π.Lfun ∧ M.completed v = π.completed := by
  obtain ⟨d,⟨_,a⟩,_⟩ := subfields j (family_system m) (reference (family_system m).datum) W hs
  exact ⟨_,_,_,a,a.arithmetic,a.automorphic,a.rank,a.global⟩

end Level23.Artin.CubicFamily
