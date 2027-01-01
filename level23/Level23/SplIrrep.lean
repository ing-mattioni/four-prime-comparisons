module
public import Level23.SplFourier

/-! The three non-isomorphic constituents, and the regular decomposition
over each characteristic-zero field. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open ArtinMotive
variable (m : Parameter) (k : Type) [Field k]

abbrev trivialR := Representation.trivial k Absolute k

def alt : Representation k Absolute k where
  toFun c := sg k (onto m c) • (1 : Module.End k k)
  map_one' := by simp [sg]
  map_mul' c d := by rw [map_mul,sg_mul]; ext; simp [mul_comm]

abbrev standard : Representation k Absolute (Plane k) := (st k).comp (onto m)

theorem one_simple (ρ : Representation k Absolute k) : ρ.IsIrreducible := by
  let : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥,⊤,fun h => (bot_ne_top : (⊥ : Submodule k k) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro W h
  have hw : W.toSubmodule ≠ ⊥ := fun e => h (Subrepresentation.toSubmodule_injective e)
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro y _
  simpa [smul_eq_mul,h0] using W.toSubmodule.smul_mem (y / x) hx

private theorem matrix_on_triple (s : S) (v : Fin 3 → k)
    (hv : v 0 + v 1 + v 2 = 0) (i : Fin 2) :
    ((std s).map (Int.castRingHom k)).mulVec (fun j => v j.castSucc) i =
      v (s.symm i.castSucc) := by
  have h (j : Fin 3) : s j = i.castSucc ↔ j = s.symm i.castSucc :=
    s.eq_symm_apply.symm
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.map_apply,std_apply,h]
  generalize s.symm i.castSucc = l
  fin_cases l <;> norm_num
  linear_combination -hv

def triple : (ArtinMotive.reduced k (pointsAction (Geom.F m))).Equiv (standard m k) :=
  .mk (ArtinMotive.coordinates k (Geom.points m)) fun g => by
    apply LinearMap.ext
    intro f
    ext i
    change f.val (pointsAction (Geom.F m) g⁻¹ (Geom.points m i.castSucc)) =
      ((std (onto m g)).map (Int.castRingHom k)).mulVec
        (fun j => f.val (Geom.points m j.castSucc)) i
    have hs : f.val (Geom.points m 0) + f.val (Geom.points m 1) + f.val (Geom.points m 2) = 0 := by
      rw [← Fin.sum_univ_three (fun j => f.val (Geom.points m j)), Equiv.sum_comp (Geom.points m) f.val]
      exact f.property
    rw [Geom.points_action,matrix_on_triple k _ (fun j => f.val (Geom.points m j)) hs]
    rw [map_inv,map_inv]
    rfl

variable [CharZero k]

theorem standard_simple : (standard m k).IsIrreducible :=
  (CubicProjector.equiv_simple (triple m k)).mp (Geom.simple m k)

theorem line_distinct : IsEmpty ((trivialR k).Equiv (alt m k)) := by
  constructor
  intro e
  obtain ⟨g,hg⟩ := onto_surj m (Equiv.swap 0 1)
  have he := LinearMap.congr_fun (e.isIntertwining' g) 1
  change e 1 = sg k (onto m g) * e 1 at he
  rw [hg,sg,Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at he
  have hh : e 1 ≠ 0 := fun h => one_ne_zero (e.toLinearEquiv.injective (h.trans (map_zero e.toLinearEquiv).symm))
  norm_num at he
  exact hh (by linear_combination he / 2)

abbrev regular := ((trivialR k).prod (alt m k)).prod ((standard m k).prod (standard m k))

def decomposition : (H m k).Equiv (regular m k) :=
  .mk (decompose m k) fun g => LinearMap.ext (decompose_action m k g)

end
end Level23.Artin.CubicFamily.Split
