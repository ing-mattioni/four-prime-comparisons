module
public import Level23.LatticeTopology
public import Level23.AutomorphicSmooth
public import Mathlib.Topology.LocallyConstant.Basic

/-!
Right translations of every algebraic vector by the compact open subgroup
K₁ form a finite orbit. Its sum is a level vector without passage to an
abstract integral of function-space valued maps.
-/
@[expose] public section
open Topology Filter
open scoped Classical
namespace Level23.Adelic.Automorphic
noncomputable section

def move (f : space) (k : K1) : space := action (inc k) f

theorem move_mul (f : space) (k l : K1) :
    move f (k*l) = action (inc k) (move f l) := by
  simp [move]

theorem locally_constant (f : space) : IsLocallyConstant (move f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro k
  have hc : Continuous (fun l : K1 => (k : G F)⁻¹ * (l : G F)) :=
    continuous_const.mul continuous_subtype_val
  have h : Tendsto (fun l : K1 => (k : G F)⁻¹ * (l : G F)) (𝓝 k) (𝓝 1) := by
    simpa using hc.tendsto k
  filter_upwards [h.eventually (smooth f)] with l hl
  have he := congrArg (action (inc k)) hl
  change action (inc k) (action (inc ((k : G F)⁻¹ * l)) f) = _ at he
  rw [← Module.End.mul_apply,← map_mul,← map_mul,mul_inv_cancel_left] at he
  exact he

theorem orbit_finite (f : space) : (Set.range (move f)).Finite := by
  let _ : CompactSpace K1 := isCompact_iff_compactSpace.mp level_compact
  exact (locally_constant f).range_finite

def images (f : space) := (orbit_finite f).toFinset

theorem in_images (f u : space) : u ∈ images f ↔ ∃ k, move f k = u :=
  (orbit_finite f).mem_toFinset

theorem images_nonempty (f : space) : (images f).Nonempty :=
  ⟨_,(in_images f _).mpr ⟨1,rfl⟩⟩

def sweep (f : space) := ∑ u ∈ images f, u

theorem move_images (f u : space) (hu : u ∈ images f) (k : K1) :
    action (inc k) u ∈ images f := by
  obtain ⟨l,rfl⟩ := (in_images f u).mp hu
  exact (in_images f _).mpr ⟨k*l,move_mul f k l⟩

theorem inverse_move (k : K1) (u : space) :
    action (inc k) (action (inc (k⁻¹ : K1)) u) = u := by
  rw [← Module.End.mul_apply,← map_mul,← map_mul]
  simp

theorem level_sum (f : space) (k : K1) : action (inc k) (sweep f) = sweep f := by
  unfold sweep
  rw [map_sum]
  refine Finset.sum_bij' (fun u _ => action (inc k) u)
    (fun u _ => action (inc (k⁻¹ : K1)) u)
    (fun u hu => move_images f u hu k) (fun u hu => move_images f u hu k⁻¹)
    (fun u _ => ?_) (fun u _ => inverse_move k u) (fun _ _ => rfl)
  simpa only [inv_inv] using inverse_move k⁻¹ u

end
end Level23.Adelic.Automorphic
