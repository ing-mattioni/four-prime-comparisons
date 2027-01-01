module
public import Level23.GeoAllPlaces

/-! Computing reverse characteristic polynomials on a projected subspace
does not require a basis adapted to the projection. -/
@[expose] public section
open Module Polynomial
namespace Level23.LineB.Local
noncomputable section

variable {k K V W : Type*} [Field k] [Field K]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [FiniteDimensional k V] [FiniteDimensional k W]

theorem sylvester (a : V →ₗ[k] W) (j : W →ₗ[k] V) :
    (j.comp a).charpoly.reverse = (a.comp j).charpoly.reverse := by
  let b := Module.finBasis k V
  let c := Module.finBasis k W
  have h := congrArg Polynomial.reverse
    (Matrix.charpoly_mul_comm' (LinearMap.toMatrix c b j) (LinearMap.toMatrix b c a))
  rw [reverse_X_pow_mul,reverse_X_pow_mul,← LinearMap.toMatrix_comp,
    ← LinearMap.toMatrix_comp,LinearMap.charpoly_toMatrix,LinearMap.charpoly_toMatrix] at h
  exact h

theorem on_image (a : V →ₗ[k] W) (j : W →ₗ[k] V) (hj : a.comp j = LinearMap.id)
    (T : End k V) (S : End k W) (h : T.comp j = j.comp S) :
    (T * (j.comp a)).charpoly.reverse = S.charpoly.reverse := by
  change (T.comp (j.comp a)).charpoly.reverse = _
  rw [← LinearMap.comp_assoc,sylvester,h,← LinearMap.comp_assoc,hj,LinearMap.id_comp]

theorem trace_image (a : V →ₗ[k] W) (j : W →ₗ[k] V) (hj : a.comp j = LinearMap.id) :
    LinearMap.trace k V (j.comp a) = (finrank k W : k) := by
  rw [LinearMap.trace_comp_comm',hj,LinearMap.trace_id]

theorem charpoly_change {X : Type*} [Fintype X] [DecidableEq X] (ι : k →+* K)
    (M : Matrix X X k) :
    (ι.mapMatrix M).charpolyRev = M.charpolyRev.map ι := by
  unfold Matrix.charpolyRev
  rw [← coe_mapRingHom, RingHom.map_det,map_sub,map_one]
  congr 1
  ext i j
  simp [Matrix.map_apply]

end
end Level23.LineB.Local
