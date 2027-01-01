module
public import Level23.LatticeTopology
public import Level23.AutomorphicSmooth

/-! Coordinate maps and the copy of GL₂(ℚₚ) supported at one place. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

def atP (v : Place) : G F →* G (localRing v) := glMap (pv v)

theorem atP_apply (v : Place) (g : G F) (i j : Fin 2) : atP v g i j = pv v (g i j) := rfl

theorem finite_ext {g h : G F} (he : ∀ v, atP v g = atP v h) : g = h := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply DFunLike.ext
  intro v
  apply (pad v).injective
  exact congrArg (fun M : G (localRing v) => M i j) (he v)

namespace PlaceMatrix
abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

def datum (v : Place) (x : localRing v) : F :=
  RestrictedProduct.single (fun w : Place => w.adicCompletionIntegers ℚ) v ((pad v).symm x)

def put (v : Place) (M : Mat (localRing v)) : Mat F := Matrix.of fun i j =>
  (1 : Mat F) i j + datum v ((M-1) i j)

theorem put_self (v : Place) (M : Mat (localRing v)) : (pv v).mapMatrix (put v M) = M := by
  ext i j
  change pv v ((1 : Mat F) i j + datum v ((M-1) i j)) = _
  rw [map_add]
  have h : pv v ((1 : Mat F) i j) = (1 : Mat (localRing v)) i j := by
    simp [Matrix.one_apply,apply_ite (pv v)]
  rw [h]
  change _ + pad v (RestrictedProduct.single (fun w : Place => w.adicCompletionIntegers ℚ)
    v ((pad v).symm ((M-1) i j)) v) = _
  rw [RestrictedProduct.single_eq_same,(pad v).apply_symm_apply,Matrix.sub_apply]
  abel

theorem put_ne {v w : Place} (h : w ≠ v) (M : Mat (localRing v)) :
    (pv w).mapMatrix (put v M) = 1 := by
  ext i j
  change pv w ((1 : Mat F) i j + datum v ((M-1) i j)) = _
  rw [map_add]
  change _ + pad w (RestrictedProduct.single (fun u : Place => u.adicCompletionIntegers ℚ)
    v ((pad v).symm ((M-1) i j)) w) = _
  rw [RestrictedProduct.single_eq_of_ne _ _ h,map_zero,add_zero]
  simp [Matrix.one_apply,apply_ite (pv w)]

theorem put_inv (v : Place) {M N : Mat (localRing v)} (h : M * N = 1) :
    put v M * put v N = 1 := by
  apply Matrix.ext
  intro i j
  apply DFunLike.ext
  intro w
  apply (pad w).injective
  suffices (pv w).mapMatrix (put v M * put v N) = (pv w).mapMatrix 1 from
    congrArg (fun m : Mat (localRing w) => m i j) this
  rw [map_mul,map_one]
  by_cases hw : w = v
  · subst w
    rw [put_self,put_self,h]
  · rw [put_ne hw,put_ne hw,one_mul]

def unit (v : Place) (g : G (localRing v)) : G F where
  val := put v g.val
  inv := put v g.inv
  val_inv := put_inv v g.val_inv
  inv_val := put_inv v g.inv_val

theorem unit_self (v : Place) (g : G (localRing v)) : atP v (unit v g) = g :=
  Units.ext (put_self v g.val)

theorem unit_ne {v w : Place} (h : w ≠ v) (g : G (localRing v)) :
    atP w (unit v g) = 1 := Units.ext (put_ne h g.val)
end PlaceMatrix

open PlaceMatrix in
def singleP (v : Place) : G (localRing v) →* G F where
  toFun := unit v
  map_one' := by
    apply finite_ext
    intro w
    rw [map_one]
    by_cases hw : w = v
    · subst w; exact unit_self _ _
    · exact unit_ne hw _
  map_mul' g h := by
    apply finite_ext
    intro w
    rw [map_mul]
    by_cases hw : w = v
    · subst w; rw [unit_self,unit_self,unit_self]
    · rw [unit_ne hw,unit_ne hw,unit_ne hw,one_mul]

theorem atP_self (v : Place) (g : G (localRing v)) : atP v (singleP v g) = g :=
  PlaceMatrix.unit_self _ _

theorem atP_ne {v w : Place} (h : w ≠ v) (g : G (localRing v)) :
    atP w (singleP v g) = 1 := PlaceMatrix.unit_ne h _

def embedP (v : Place) := Automorphic.inc.comp (singleP v)

@[simp] theorem arch_embedP (v : Place) (g : G (localRing v)) : arch (embedP v g) = 1 :=
  arch_join _ _

@[simp] theorem finite_embedP (v : Place) (g : G (localRing v)) :
    finitePart (embedP v g) = singleP v g :=
  finite_join _ _

theorem embedP_injective (v : Place) : Function.Injective (embedP v) := by
  intro g h he
  simpa only [finite_embedP,atP_self] using congrArg (fun x => atP v (finitePart x)) he

end
end Level23.Adelic
