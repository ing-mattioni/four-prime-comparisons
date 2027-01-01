module
public import Level23.SplSubfield

/-! The automorphic identity descends to a simple summand of H⁰ of any
subfield. Its Euler determinants are taken on the original geometric
subspace, not merely on its pullback to the normal closure. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open ArtinMotive Reciprocity Adelic.Uniform ArtinMotive.Geometry
local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} {B : Type} [Field B] [NumberField B] (j : B →ₐ[ℚ] L m)

def SubfieldFibre (W : SubfieldSpace B Qbar) (ι : Qbar →+* ℂ) (M : Factors) (π : Partner m) : Prop :=
  ∃! R : Representation ℂ Gal(L m/ℚ) (changeCoeffs W ι).toSubmodule,
    (changeCoeffs W ι).toRepresentation = R.comp (Geom.restrict m) ∧
    Geom.ArithmeticData R M π.conductor π.parities.1 π.parities.2

structure SubfieldMatch (W : SubfieldSpace B Qbar) (T : Cycle m Qbar)
    (M : Factors) (π : Partner m) : Prop where
  upstairs : Match (pull j W).range T M π
  rank : Module.finrank Qbar W.toSubmodule = π.degree
  simple : ∀ (k : Type) [Field k] [CharZero k] (ι : Qbar →+* k),
    (changeCoeffs W ι).toRepresentation.IsIrreducible ∧
    Module.finrank k (changeCoeffs W ι).toSubmodule = π.degree
  arithmetic : ∀ ι : Qbar →+* ℂ, SubfieldFibre W ι M π
  automorphic : π.CuspidalUnitary
  global : ∃ h : M.Valid, M.ordinary h = π.Lfun ∧ M.completed h = π.completed

theorem transfer {W : SubfieldSpace B Qbar} {T : Cycle m Qbar}
    {M : Factors} {π : Partner m} (a : Match (pull j W).range T M π) :
    SubfieldMatch j W T M π := by
  refine ⟨a,(pullEquiv j W).toLinearEquiv.finrank_eq.trans a.rank,?_,?_,a.automorphic,
    ⟨a.valid,a.ordinary _,a.completed _⟩⟩
  · intro k _ _ ι
    have e := pullEquiv j (changeCoeffs W ι)
    rw [pull_change] at e
    obtain ⟨hs,hd⟩ := a.simple k ι
    exact ⟨(CubicProjector.equiv_simple e).mpr hs,e.toLinearEquiv.finrank_eq.trans hd⟩
  intro ι
  have e := pullEquiv j (changeCoeffs W ι)
  rw [pull_change] at e
  obtain ⟨R,⟨he,hR⟩,_⟩ := a.arithmetic ι
  rw [he] at e
  exact Geom.descended_data e hR

theorem subfields (h : System m) (J : Inducing h.datum) (W : SubfieldSpace B Qbar)
    (hs : W.toRepresentation.IsIrreducible) :
    ∃! d : Shape Qbar, (pull j W).range = locus m d ∧
      SubfieldMatch j W (preferred m d) (artinFactors m d) (partner h J d) := by
  have hu := (CubicProjector.equiv_simple (pullEquiv j W)).mp hs
  obtain ⟨d,⟨he,ha⟩,_⟩ := every_summand h J _ hu
  exact ⟨d,⟨he,transfer j ha⟩,fun _ e => locus_injective m (e.1.symm.trans he)⟩

end
end Level23.Artin.CubicFamily.Split
