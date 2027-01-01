module
public import Level23.GeoBridgeGalois

/-! The permutation representation on the geometric points of a finite
Galois field factors through the Galois group of the field itself.
Every orbit projector therefore defines the same matrix on that quotient. -/
@[expose] public section
open Level23.Artin Level23.ArtinMotive Level23.ArtinMotive.Geometry
open scoped Classical
namespace Level23.LineB.Corner
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable (F : IntermediateField ℚ Qbar) [NumberField F] [IsGalois ℚ F]

def quotientMap : Absolute →* Gal(F/ℚ) := AlgEquiv.restrictNormalHom F

omit [NumberField F] in
theorem quotient_surj : Function.Surjective (quotientMap F) :=
  AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := F) Qbar

theorem kernel : (quotientMap F).ker ≤ (geometricAction F).ker := by
  intro g hg
  have he (z : F) : g z.val = z.val := by
    have hu : quotientMap F g = 1 := hg
    have hv : algebraMap F Qbar (quotientMap F g z) = g z.val :=
      AlgEquiv.restrictNormal_commutes g F z
    rw [hu] at hv
    exact hv.symm
  have hp : pointsAction F g = 1 := by
    apply Equiv.ext
    intro x
    apply AlgHom.ext
    intro z
    have hx : (algebraMap F Qbar) (quotientMap F (pointLift F x) z) = x z :=
      (AlgEquiv.restrictNormal_commutes (pointLift F x) F z).trans (pointLift_apply F x z)
    change g (x z) = x z
    rw [← hx]
    exact he _
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro x
  obtain ⟨y,rfl⟩ := (pointsEquiv F).surjective x
  rw [pointsEquiv_action,hp]
  rfl

def quotientAction : Gal(F/ℚ) →* Equiv.Perm (GeometricPoint F) :=
  (quotientMap F).liftOfRightInverseAux (Function.surjInv (quotient_surj F))
    (Function.surjInv_eq (quotient_surj F)) (geometricAction F) (kernel F)

theorem quotient_apply (g : Absolute) :
    quotientAction F (quotientMap F g) = geometricAction F g :=
  MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _

theorem quotient_linear (k : Type*) [Field k] (g : Absolute) :
    hZero k (quotientAction F) (quotientMap F g) = hZero k (geometricAction F) g := by
  apply LinearMap.ext
  intro f
  funext x
  change f (quotientAction F (quotientMap F g)⁻¹ x) = f (geometricAction F g⁻¹ x)
  rw [← map_inv,quotient_apply]

namespace Piece
variable {k K : Type*} [Field k] [Field K] (P : Piece (geometricAction F) k)

def onQuotient : Piece (quotientAction F) k where
  p := P.p
  idem := P.idem
  equivariant h := by
    obtain ⟨g,rfl⟩ := quotient_surj F h
    rw [action,quotient_linear]
    exact P.equivariant g

theorem quotient_simple : (P.onQuotient F).Simple ↔ P.Simple := by
  have he (q : Matrix (GeometricPoint F) (GeometricPoint F) k) :
      (∀ h, Commute q (action (quotientAction F) k h)) ↔
      (∀ g, Commute q (action (geometricAction F) k g)) := by
    rw [(quotient_surj F).forall]
    simp only [action,quotient_linear]
  simp only [Simple,Primitive,onQuotient,he]

theorem quotient_extend (ι : k →+* K) :
    (P.onQuotient F).extend ι = (P.extend ι).onQuotient F := rfl

theorem quotient_rep :
    (P.onQuotient F).rep.comp (quotientMap F) = P.rep := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (quotient_linear F k g) x.val

end Piece
end
end Level23.LineB.Corner
