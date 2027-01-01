module
public import Level23.GeoPacket

/-! Uniform geometric reciprocity. The output is chosen before the coefficient
embedding, and independently of all choices of ordering at finite places. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Artin.CubicFamily.Geom
noncomputable section
open Reciprocity Adelic.Uniform ArtinMotive ArtinMotive.Geometry ArtinMotive.FullSymmetric
local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} (h : System m)

theorem every_summand (J : Inducing h.datum) (W : Subobject m)
    (hs : W.toRepresentation.IsIrreducible) :
    ∃ (P : Projector m) (M : Factors) (π : Packet m),
      Match W P M π ∧ (π = .trivial ∨ π = .plane h J) ∧
      ∀ Q : Projector m, realized m Q Qbar = pullback m W → Q = P := by
  obtain ⟨P,hP,_⟩ := realizations m W hs
  have uniq : ∀ Q : Projector m, realized m Q Qbar = pullback m W → Q = P :=
    fun _ hQ => (geometric_descent m W).unique hQ hP.image
  rcases hP.complex with ⟨hr,_,⟨e⟩⟩ | ⟨hr,_,⟨e⟩⟩
  · exact ⟨P,lineM,.trivial,line_match hP hr e,.inl rfl,uniq⟩
  · exact ⟨P,galoisFactors m,.plane h J,plane_match hP hr e h J,.inr rfl,uniq⟩

namespace Match
variable {W : Subobject m} {P P' : Projector m} {M M' : Factors} {π π' : Packet m}

theorem factors (a : Match W P M π) : M = π.factors :=
  congrArg₂ Factors.mk (funext a.finite) (funext a.infinity)

theorem unique (a : Match W P M π) (b : Match W P' M' π') :
    P = P' ∧ M = M' ∧ π.factors = π'.factors ∧
      π.Lfun = π'.Lfun ∧ π.completed = π'.completed := by
  have e := π.equal_degree π' (a.rank.symm.trans b.rank)
  exact ⟨(geometric_descent m W).unique a.projector.image b.projector.image,
    a.factors.trans (e.1.trans b.factors.symm),e⟩

end Match

theorem geometric_surj (m : Parameter) : Function.Surjective (geometricAction (F m)) := by
  intro u
  obtain ⟨g,hg⟩ := points_surjective m ((pointsEquiv (F m)).permCongr.symm u)
  exact ⟨g,(congrArg (pointsEquiv (F m)).permCongr hg).trans
    ((pointsEquiv (F m)).permCongr.apply_symm_apply u)⟩

/-- Both possibilities occur for each parameter, on the indicated subspaces. -/
theorem both (J : Inducing h.datum) :
    (∃ P : Projector m, Match (cut (geometricAction (F m)) Qbar .constants)
      P lineM .trivial) ∧
    (∃ P : Projector m, Match (cut (geometricAction (F m)) Qbar .reduced)
      P (galoisFactors m) (.plane h J)) := by
  let σ := geometricAction (F m)
  let : Nontrivial (GeometricPoint (F m)) :=
    (pointsEquiv (F m)).symm.surjective.nontrivial
  constructor
  · obtain ⟨P,hP,_⟩ := realizations m (cut σ Qbar .constants)
      ((simple_iff Qbar (geometric_surj m) _).mpr (.inl rfl))
    have hr := (trivialEquiv σ Qbar).toLinearEquiv.finrank_eq.trans (Module.finrank_self Qbar)
    rcases hP.complex with ⟨hd,_,⟨e⟩⟩ | ⟨hd,_⟩
    · exact ⟨P,line_match hP hd e⟩
    · exact absurd (hr.symm.trans hd) (by decide)
  · obtain ⟨P,hP,_⟩ := realizations m (cut σ Qbar .reduced)
      ((simple_iff Qbar (geometric_surj m) _).mpr (.inr rfl))
    have ha := ArtinMotive.dimension Qbar (GeometricPoint (F m))
    rw [(scheme m).card] at ha
    have hr := (reducedEquiv σ Qbar).toLinearEquiv.finrank_eq
    rcases hP.complex with ⟨hd,_⟩ | ⟨hd,_,⟨e⟩⟩
    · have he := hr.symm.trans hd
      rw [he] at ha
      contradiction
    · exact ⟨P,plane_match hP hd e h J⟩

end
end Level23.Artin.CubicFamily.Geom
