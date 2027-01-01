module
public import Level23.LocalInduction

/-! Explicit all-rank local factors, including ramified factors, from cosets and a character.
In the formulas, g normalizes the inertia image I. -/
@[expose] public section
open Level23.LocalInduction
open scoped Classical
namespace Level23.Monomial.Chart
noncomputable section
variable {G k ι : Type*} [Group G] [Field k] [CharZero k] {H : Subgroup G}
  (D : Chart H ι) (χ : H →* k) [Fintype ι] (I : Subgroup G) [Fintype I]

def localMatrix (g : G) : Matrix ι ι k :=
  Matrix.of fun j i => (Fintype.card I : k)⁻¹ * ∑ u : I,
    if D.idx (g * u.val * D.r i) = j then χ (D.part (g * u.val * D.r i)) else 0

omit [CharZero k] in
theorem toMatrix_avg (g : G) :
    LinearMap.toMatrix (Pi.basisFun k ι) (Pi.basisFun k ι)
      ((Fintype.card I : k)⁻¹ • ∑ u : I, D.model χ (g * u.val)) = D.localMatrix χ I g := by
  ext i j
  simp only [map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply, D.entry,
    smul_eq_mul, localMatrix, Matrix.of_apply]

theorem local_det (g : G) (hg : g ∈ Subgroup.normalizer I) (x : k) :
    LinearMap.det (1 - x • frobenius (D.model χ) I g hg) =
      Matrix.det (1 - x • D.localMatrix χ I g) := by
  rw [det_formula, ← LinearMap.det_toMatrix (Pi.basisFun k ι),
    map_sub, LinearMap.toMatrix_one, map_smul, D.toMatrix_avg]

theorem local_trace (g : G) (hg : g ∈ Subgroup.normalizer I) :
    LinearMap.trace k _ (frobenius (D.model χ) I g hg) =
      (Fintype.card I : k)⁻¹ * ∑ u : I, ∑ i,
        if D.idx (g * u.val * D.r i) = i then χ (D.part (g * u.val * D.r i)) else 0 := by
  simp only [trace_formula, D.trace]

theorem fixed_rank :
    (Module.finrank k (fixed (D.model χ) I) : k) =
      (Fintype.card I : k)⁻¹ * ∑ u : I, ∑ i,
        if D.idx (u.val * D.r i) = i then χ (D.part (u.val * D.r i)) else 0 := by
  have he : frobenius (D.model χ) I 1 (Subgroup.one_mem _) = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (show D.model χ 1 v.val = v.val by rw [map_one]; rfl)
  simpa only [he, LinearMap.trace_id, one_mul] using
    D.local_trace χ I 1 (Subgroup.one_mem _)

end
end Level23.Monomial.Chart
