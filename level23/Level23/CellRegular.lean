module
public import Level23.CellRegularProd

/-! The local factor on the full six-dimensional representation, with
no restriction on the ramification type and no loss of multiplicity. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical
namespace Level23.Cell
noncomputable section
open Adelic.Uniform Artin Artin.CubicFamily Artin.CubicFamily.Split ArtinExtension Reciprocity LineB LineB.Tate
local notation "Qbar" => AlgebraicClosure ℚ

variable {m : Parameter} (h : System m) (J : Inducing h.datum)
    {k : Type} [Field k] [CharZero k]

include h J

theorem regular_const (ℓ j : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k) (σ : k →+* ℂ) :
    LocalMatch (cyclotomic (trivialR k) ℓ j i) σ ℓ (tate lineM j) := by
  have hm := match_locus h J (Kind.unit.slot Qbar) _ Kind.unit.realized
  have hk : (Geom.restrict m).ker ≤ (trivialR k).ker := fun _ _ => rfl
  exact absolute_match _ (of_model (d := Kind.unit) (trivialR k) hk (constantEquiv m k).symm hm) ℓ j i σ

theorem regular_sign (ℓ j : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k) (σ : k →+* ℂ) :
    LocalMatch (cyclotomic (alt m k) ℓ j i) σ ℓ (tate (signFactors m) j) := by
  have hm := match_locus h J (Kind.sign.slot Qbar) _ Kind.sign.realized
  have hk : (Geom.restrict m).ker ≤ (alt m k).ker := by
    intro g hg
    have hu : onto m g = 1 := by
      change action m (Geom.restrict m g) = 1
      rw [MonoidHom.mem_ker.mp hg,map_one]
    rw [MonoidHom.mem_ker]
    change sg k (onto m g) • (1 : Module.End k k) = 1
    simp [hu,sg]
  exact absolute_match _ (of_model (d := Kind.sign) (alt m k) hk (alternatingEquiv m k).symm hm) ℓ j i σ

theorem regular_plane (ℓ j : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k) (σ : k →+* ℂ) :
    LocalMatch (cyclotomic (standard m k) ℓ j i) σ ℓ (tate (galoisFactors m) j) := by
  have hm := match_locus h J (Kind.plane.slot Qbar) _ Kind.plane.realized
  have hk : (Geom.restrict m).ker ≤ (standard m k).ker := by
    intro g hg
    have hu : onto m g = 1 := by
      change action m (Geom.restrict m g) = 1
      rw [MonoidHom.mem_ker.mp hg,map_one]
    rw [MonoidHom.mem_ker,standard,MonoidHom.comp_apply,hu,map_one]
  exact absolute_match _ (of_model (d := Kind.plane) (standard m k) hk (graphEquiv m none).symm hm) ℓ j i σ

def pairData (A B : Factors) : Factors where
  poly p := A.poly p * B.poly p
  scale s := A.scale s * B.scale s

theorem regular_match_over (ℓ j : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k) (σ : k →+* ℂ) :
    LocalMatch (cyclotomic (H m k) ℓ j i) σ ℓ (tate (splittingFactors m) j) := by
  have ha := regular_const h J ℓ j i σ
  have hb := regular_sign h J ℓ j i σ
  have hc := regular_plane h J ℓ j i σ
  have hd := local_prod (D := pairData (tate lineM j) (tate (signFactors m) j)) ha hb (fun _ => rfl)
  have he := local_prod (D := pairData (tate (galoisFactors m) j) (tate (galoisFactors m) j))
    hc hc (fun _ => rfl)
  apply local_transport (cyclotomic_equiv (decomposition m k) ℓ j i)
  rw [Split.regular,cyclotomic_prod,cyclotomic_prod,cyclotomic_prod]
  apply local_prod hd he
  intro p
  simp only [pairData,tate,splitting_poly,pow_two,mul_comp]

theorem regular_match (ℓ j : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) :
    LocalMatch (cyclotomic (H m (PadicAlgCl ℓ)) ℓ j (padicMap ℓ)) σ ℓ
      (tate (splittingFactors m) j) :=
  regular_match_over h J ℓ j (padicMap ℓ) σ

end
end Level23.Cell
