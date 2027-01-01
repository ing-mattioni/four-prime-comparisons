module
public import Level23.GeoInterface

/-! Regular action on actual geometric points of the splitting field. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open ArtinMotive ArtinMotive.Geometry Geom
variable (m : Parameter)

abbrev Ω := GeometricPoint (L m)
abbrev gal := geometricAction (L m)
def onto : Absolute →* S := (action m).comp (restrict m)
theorem onto_surj : Function.Surjective (onto m) :=
  (action_surjective m).comp (restrict_surjective m)

def perm : Gal(L m/ℚ) ≃ S := Equiv.ofBijective (action m) (action_bijective m)

def fieldPoint (g : Gal(L m/ℚ)) : Points (L m) := (embed m).comp g.toAlgHom

theorem fieldPoint_injective : Function.Injective (fieldPoint m) := by
  intro g h e
  apply AlgEquiv.ext
  intro x
  exact (embed m).injective (DFunLike.congr_fun e x)

theorem fieldPoint_bijective : Function.Bijective (fieldPoint m) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fieldPoint_injective m,?_⟩
  rw [AlgHom.card,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

def point : S ≃ Ω m :=
  (perm m).symm.trans ((Equiv.ofBijective (fieldPoint m) (fieldPoint_bijective m)).trans
    (pointsEquiv (L m)))

theorem point_action (c : Absolute) (s : S) :
    gal m c (point m s) = point m (onto m c * s) := by
  obtain ⟨g,rfl⟩ := (perm m).surjective s
  have he : onto m c * perm m g = perm m (restrict m c * g) := (map_mul (action m) _ _).symm
  rw [he]
  simp only [point,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.ofBijective_apply,gal,
    pointsEquiv_action]
  apply congrArg (pointsEquiv (L m))
  apply AlgHom.ext
  intro x
  let : Algebra (L m) (AlgebraicClosure ℚ) := (embed m).toAlgebra
  exact (AlgEquiv.restrictNormal_commutes c (L m) (g x)).symm

end
end Level23.Artin.CubicFamily.Split
