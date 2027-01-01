module
public import Level23.SplBridgeRestricted

/-! Characteristic polynomial of a product with possibly different
coordinate modules, including zero-dimensional ones. -/
@[expose] public section
open Module Polynomial
open scoped Classical
namespace Level23.LineB.Local
noncomputable section

universe u v
variable {k : Type*} [Field k] {ι : Type u} [Fintype ι]

theorem component_charpoly (W : ι → Type v) [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    [∀ i, FiniteDimensional k (W i)] (T : ∀ i, End k (W i))
    (S : End k ((i : ι) → W i)) (h : ∀ x i, S x i = T i (x i)) :
    S.charpoly = ∏ i, (T i).charpoly := by
  revert W
  refine Fintype.induction_empty_option (P := fun α _ => ∀ (W : α → Type v)
      [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, FiniteDimensional k (W i)]
      (T : ∀ i, End k (W i)) (S : End k ((i : α) → W i)),
      (∀ x i, S x i = T i (x i)) → S.charpoly = ∏ i, (T i).charpoly) ?_ ?_ ?_ ι
  · intro α β _ e ih W _ _ _ T S h
    let : Fintype α := Fintype.ofEquiv β e.symm
    let l := (LinearEquiv.piCongrLeft k W e).symm
    rw [← l.charpoly_conj S,← Equiv.prod_comp e]
    apply ih (fun i => W (e i)) (fun i => T (e i))
    intro x i
    change S (l.symm x) (e i) = _
    rw [h]
    exact congrArg (T (e i)) (congrFun (l.apply_symm_apply x) i)
  · intro W _ _ _ T S _
    rw [Subsingleton.elim S 0,LinearMap.charpoly_zero,Module.finrank_zero_of_subsingleton,
      pow_zero,Fintype.prod_empty]
  intro α _ ih W _ _ _ T S h
  let l := LinearEquiv.piOptionEquivProd (M := W) k
  let U : End k ((i : α) → W (some i)) := LinearMap.pi fun i =>
    (T (some i)).comp (LinearMap.proj i)
  have he : l.conj S = (T none).prodMap U := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (h (l.symm x) none) (funext fun i => h (l.symm x) (some i))
  rw [← l.charpoly_conj S,he,LinearMap.charpoly_prodMap,Fintype.prod_option,
    ih (fun i => W (some i)) (fun i => T (some i)) U (fun _ _ => rfl)]

theorem reverse_product (T : ι → k[X]) :
    (∏ i, T i).reverse = ∏ i, (T i).reverse := by
  suffices hh : ∀ s : Finset ι, (∏ i ∈ s, T i).reverse = ∏ i ∈ s, (T i).reverse from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty,← C_1,reverse_C]
  | insert x s hx ih => rw [Finset.prod_insert hx,Finset.prod_insert hx,reverse_mul_of_domain,ih]

end
end Level23.LineB.Local
