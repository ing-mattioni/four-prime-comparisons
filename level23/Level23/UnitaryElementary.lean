module
public import Level23.UnitaryTensorAction

/-!
Each finite variation of the distinguished unit vectors by local cyclic
translates occurs in the adelic indexing family. The tensor depends only
on the local vectors, independently of representatives.
-/
@[expose] public section
open scoped Classical
namespace Level23.Adelic.Automorphic.Tensor
noncomputable section

theorem atP_tuple (f : ∀ v, G (localRing v)) (L : List Place) (hn : L.Nodup) (v : Place) :
    atP v (L.map fun w => singleP w (f w)).prod =
      if v ∈ L then f v else 1 := by
  induction L with
  | nil => simp
  | cons w t ih =>
    obtain ⟨hw,ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.prod_cons,map_mul,ih ht]
    by_cases h : v = w
    · subst v; simp [atP_self,hw]
    · simp [atP_ne h,h]

theorem realize (g : G ℝ) (f : ∀ v, G (localRing v))
    (hf : ∀ᶠ v in Filter.cofinite, primeVector v (f v) = primeVector v 1) :
    ∃ x : G A, arch x = g ∧ ∀ v,
      primeVector v (atP v (finitePart x)) = primeVector v (f v) := by
  have hs : {v | primeVector v (f v) ≠ primeVector v 1}.Finite := hf
  let s := hs.toFinset
  refine ⟨join g (s.toList.map fun w => singleP w (f w)).prod,arch_join _ _,?_⟩
  intro v
  rw [finite_join,atP_tuple f s.toList s.nodup_toList v]
  split
  · rfl
  · rename_i hv
    symm
    simpa [s] using hv

theorem pure_eq {g h : G A} (ha : realVector (arch g) = realVector (arch h))
    (hp : ∀ v, primeVector v (atP v (finitePart g)) =
      primeVector v (atP v (finitePart h))) :
    pureVector g = pureVector h := by
  have he (k : G A) : inner ℂ (pureVector k) (pureVector g) =
      inner ℂ (pureVector k) (pureVector h) := by
    simp only [pure_inner,kernel,ha,hp]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,he g,he h,
    sub_self,sub_self,sub_self]

theorem prime_unit (v : Place) (g : G (localRing v)) :
    inner ℂ (primeVector v g) (primeVector v g) = 1 := by
  rw [prime_inner,inv_mul_cancel]
  exact petersson.local_one v 1 (levelP v).one_mem

theorem real_unit (g : G ℝ) :
    inner ℂ (realVector g) (realVector g) = 1 := by
  rw [real_inner,inv_mul_cancel,map_one,petersson.unitCoeff_one]

end
end Level23.Adelic.Automorphic.Tensor
