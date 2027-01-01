module
public import Level23.UnitaryAverage
public import Level23.DimensionAdelicOne

/-!
Scalar action of the finite compact averaging operator on every finite
translate of the normalized lift. This uses the classical dimension-one
theorem via holomorphic, bounded automorphic functions.
-/
@[expose] public section
open UpperHalfPlane
open scoped Manifold Classical
namespace Level23.Adelic.Automorphic
noncomputable section

theorem inc_commutes (k : G ℝ) (w : G F) :
    join k 1 * inc w = inc w * join k 1 := by
  rw [← join_parts (join k 1 * inc w),← join_parts (inc w * join k 1)]
  simp [inc]

def translateFinite (w : G F) : space := action (inc w) generator

theorem move_finite (w : G F) (k : K1) :
    move (translateFinite w) k = translateFinite (k * w) := by
  simp [move,translateFinite]

theorem finite_weight (w : G F) (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    action (join k 1) (translateFinite w) =
      ((Real.sqrt k.det.val : ℂ) / denom k I) • translateFinite w := by
  unfold translateFinite
  rw [← Module.End.mul_apply,← map_mul,inc_commutes,map_mul,Module.End.mul_apply,
    weight_one k hp hk,map_smul]

theorem sweep_type (w : G F) : TypeOne (sweep (translateFinite w)).val := by
  let f := sweep (translateFinite w)
  refine ⟨rational _,?_,?_,?_⟩
  · intro x k ha hk
    have H : action k f = f := by
      have he : inc (finitePart k) = k := by
        change join 1 (finitePart k) = k
        simpa [ha] using join_parts k
      rw [← he]
      exact level_sum _ ⟨_,hk⟩
    exact congrFun (congrArg Subtype.val H) x
  · intro u x
    exact congrFun (congrArg Subtype.val (central_character f u)) x
  · intro x k hp hk
    have H : action (join k 1) f = ((Real.sqrt k.det.val : ℂ) / denom k I) • f := by
      unfold f sweep
      rw [map_sum,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨a,rfl⟩ := (in_images _ _).mp hu
      rw [move_finite,finite_weight _ _ hp hk]
    exact congrFun (congrArg Subtype.val H) x

theorem sweep_holomorphic (hh : ∀ x : G A, MDiff (fun z : ℍ =>
    lift (x * point z) / (Real.sqrt z.im : ℂ))) (w : G F) :
    MDiff (lowerForm (sweep (translateFinite w)).val) := by
  have he : lowerForm (sweep (translateFinite w)).val =
      ∑ u ∈ images (translateFinite w), lowerForm u.val := by
    funext z
    simp only [sweep,Submodule.coe_sum,lowerForm,Finset.sum_apply,Finset.sum_div]
  rw [he]
  apply MDifferentiable.sum
  intro u hu
  obtain ⟨a,rfl⟩ := (in_images _ _).mp hu
  rw [move_finite]
  have he' (v : G F) : lowerForm (translateFinite v).val =
      fun z : ℍ => lift (inc v * point z) / (Real.sqrt z.im : ℂ) := by
    funext z
    change lift (point z * inc v) / _ = _
    rw [point,inc_commutes]
  rw [he']
  exact hh _

theorem sweep_scalar (hh : ∀ x : G A, MDiff (fun z : ℍ =>
    lift (x * point z) / (Real.sqrt z.im : ℂ))) (w : G F) :
    ∃ c : ℂ, sweep (translateFinite w) = c • generator := by
  refine ⟨Classical.coeff (lowerForm (sweep (translateFinite w)).val) 1,?_⟩
  apply Subtype.ext
  exact (sweep_type w).unique (bound _) (sweep_holomorphic hh w)

end
end Level23.Adelic.Automorphic
