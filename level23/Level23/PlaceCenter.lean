module
public import Level23.PlaceLevel

/-! Local central characters from the global idelic character. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

def toPadic (v : Place) := Units.map (pad v).toAlgEquiv.toRingEquiv.toMonoidHom

theorem scalar_atP (v : Place) (u : Aˣ) :
    atP v (finitePart (scalar2 u)) =
      scalar2 (Units.map (pv v).toMonoidHom (finiteUnit u)) := by
  rw [show finitePart (scalar2 u) = scalar2 (finiteUnit u) from
    Matrix.GeneralLinearGroup.map_scalar _ _]
  exact Matrix.GeneralLinearGroup.map_scalar _ _

theorem embedP_scalar (v : Place) (r : (v.adicCompletion ℚ)ˣ) :
    embedP v (scalar2 (toPadic v r)) = scalar2 (asIdele v r) := by
  have ha : arch (scalar2 (asIdele v r)) = 1 := by
    rw [show arch (scalar2 (asIdele v r)) = scalar2 (realUnit (asIdele v r)) from
      Matrix.GeneralLinearGroup.map_scalar _ _,
      show realUnit (asIdele v r) = 1 from Units.ext (real_asIdele v r),map_one]
  rw [← join_parts (scalar2 (asIdele v r)),ha]
  change join 1 (singleP v _) = _
  congr 1
  apply finite_ext
  intro w
  rw [scalar_atP]
  by_cases hw : w = v
  · subst w
    rw [atP_self]
    exact congrArg scalar2 (Units.ext (pv_single_self v r).symm)
  · rw [atP_ne hw,show Units.map (pv w).toMonoidHom (finiteUnit (asIdele v r)) = 1 from
      Units.ext (pv_single_ne hw r),map_one]

def omegaP (v : Place) (r : (v.adicCompletion ℚ)ˣ) : ℂ :=
  omega (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r)

theorem Automorphic.Form.centerP (B : Automorphic.Form) (v : Place) (r : (v.adicCompletion ℚ)ˣ)
    (x : B.H) :
    B.π (embedP v (scalar2 (toPadic v r))) x = omegaP v r • x := by
  rw [embedP_scalar,B.center]
  rfl

/-- The maximal compact subgroup is described by integrality of a matrix
and its inverse. This predicate does not impose a residue condition. -/
def integralP (v : Place) (g : G (localRing v)) : Prop :=
  (∀ i j, ‖g i j‖ ≤ 1) ∧ (∀ i j, ‖g⁻¹ i j‖ ≤ 1)

theorem levelP_away {v : Place} (hv : v ≠ place23) (g : G (localRing v)) :
    g ∈ levelP v ↔ integralP v g := by
  have hn : ‖(23 : localRing v)‖ = 1 := by
    simpa [prime23] using other_norm hv
  have he (h : G (localRing v)) : condP v h ↔ ∀ i j, ‖h i j‖ ≤ 1 := by
    rw [condP,hn]
    refine ⟨fun h => h.1,fun hi => ⟨hi,hi _ _,?_⟩⟩
    rw [sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le (hi _ _) (by simp))
  rw [levelP_iff,he,he,integralP]

theorem Automorphic.Form.spherical (B : Automorphic.Form) {v : Place} (hv : v ≠ place23)
    (g : G (localRing v)) (hg : integralP v g) : B.π (embedP v g) B.vector = B.vector :=
  B.fixedP v g ((levelP_away hv g).mpr hg)

theorem Automorphic.Form.no_spherical_23 (B : Automorphic.Form) (x : B.H)
    (h : ∀ g : G (localRing place23), integralP place23 g → B.π (embedP place23 g) x = x) :
    x = 0 := by
  let r : (place23.adicCompletion ℚ)ˣ := -1
  let g := scalar2 (toPadic place23 r)
  have he : g = -1 := by
    ext i j
    simp [g,r,scalar2,toPadic,Matrix.one_apply,Matrix.scalar_apply,Matrix.diagonal_apply]
    split <;> simp
  have hi : integralP place23 g := by
    rw [he,integralP]
    simp [Matrix.one_apply]
  have H := h g hi
  rw [show g = _ from rfl,B.centerP,omegaP,show r = _ from rfl,omega_ramified,neg_one_smul] at H
  have hs : ((-1 : ℂ) - 1) • x = 0 := by
    rw [sub_smul,neg_one_smul,one_smul,H,sub_self]
  exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

end
end Level23.Adelic
