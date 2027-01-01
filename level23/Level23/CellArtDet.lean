module
public import Level23.SplBridgePackage

/-! Twisting on a covering group of a local quotient. The fixed space
and its determinant below are those of the twisted representation. -/
@[expose] public section
open Module Polynomial
open scoped Classical
namespace Level23.LineB.Tate
noncomputable section

variable {k G H V : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (q : H →* G) (χ : H →* k)

def twist : Representation k H V where
  toFun g := χ g • ρ (q g)
  map_one' := by simp
  map_mul' a b := by simp only [map_mul,smul_mul_assoc,mul_smul_comm,mul_smul]; exact smul_comm _ _ _

theorem fixed {I : Subgroup H} {J : Subgroup G} (h : I.map q = J)
    (hu : ∀ g ∈ I, χ g = 1) :
    Local.inv (twist ρ q χ) I = Local.inv ρ J := by
  subst J
  ext x
  constructor
  · intro hx
    rintro ⟨_,g,hg,rfl⟩
    have e : (χ g • ρ (q g)) x = x := hx ⟨g,hg⟩
    rw [hu g hg,one_smul] at e
    exact e
  intro hx g
  change (χ g.val • ρ (q g.val)) x = x
  rw [hu _ g.property,one_smul]
  exact hx ⟨_,g.val,g.property,rfl⟩

theorem det_scale {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n k) (c : k) :
    (c • M).charpolyRev = M.charpolyRev.comp (C c * X) := by
  change _ = compRingHom (C c * X) _
  rw [Matrix.charpolyRev,Matrix.charpolyRev,RingHom.map_det,map_sub,map_one]
  congr 2
  apply Matrix.ext
  intro i j
  simp [Matrix.map_apply,compRingHom,smul_eq_mul]
  ring

variable [FiniteDimensional k V]

theorem restricted_scale (T : Module.End k V) (c : k) :
    (c • T).charpoly.reverse = T.charpoly.reverse.comp (C c * X) := by
  let b := Module.finBasis k V
  rw [← LinearMap.charpoly_toMatrix (c • T) b,← LinearMap.charpoly_toMatrix T b,map_smul,
    Matrix.reverse_charpoly,Matrix.reverse_charpoly,det_scale]

theorem compare (S W : Submodule k V) (he : S = W)
    (T : Module.End k V) (c : k)
    (hs : ∀ x ∈ S, (c • T) x ∈ S) (hw : ∀ x ∈ W, T x ∈ W) :
    ((c • T).restrict hs).charpoly.reverse =
      ((T.restrict hw).charpoly.reverse).comp (C c * X) := by
  subst S
  rw [← restricted_scale]
  rfl

theorem determinant {I : Subgroup H} {J : Subgroup G} (h : I.map q = J)
    (hu : ∀ g ∈ I, χ g = 1) (g : H)
    (hs : ∀ x ∈ Local.inv ρ J, ρ (q g) x ∈ Local.inv ρ J) :
    ∃ ht : ∀ x ∈ Local.inv (twist ρ q χ) I,
        twist ρ q χ g x ∈ Local.inv (twist ρ q χ) I,
      Local.factor (twist ρ q χ) I g ht =
        (Local.factor ρ J (q g) hs).comp (C (χ g) * X) := by
  have he := fixed ρ q χ h hu
  have ht : ∀ x ∈ Local.inv (twist ρ q χ) I,
      twist ρ q χ g x ∈ Local.inv (twist ρ q χ) I := by
    rw [he]
    exact fun x hx => (Local.inv ρ J).smul_mem (χ g) (hs x hx)
  exact ⟨ht,compare _ _ he (ρ (q g)) (χ g) ht hs⟩

end
end Level23.LineB.Tate
