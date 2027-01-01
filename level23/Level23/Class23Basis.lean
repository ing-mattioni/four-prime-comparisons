module
public import Level23.CubicInduction
public import Mathlib.NumberTheory.NumberField.ClassNumber

/-! Integral coordinates on the actual quadratic subfield of the splitting field. -/
@[expose] public section
open NumberField Module Polynomial
namespace Level23.Artin.CubicInduction
noncomputable section

def rad : D := ⟨d, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton d)⟩

theorem rad_sq : rad ^ 2 = -23 := by
  apply Subtype.ext
  exact d_sq

def half : D := (1 + rad) / 2

theorem half_eq : half ^ 2 - half + 6 = 0 := by
  unfold half
  linear_combination rad_sq / 4

def w : 𝓞 D :=
  ⟨half, X ^ 2 - X + 6,
    by rw [← sub_neg_eq_add, sub_sub]; apply monic_X_pow_sub; compute_degree!,
    by simpa using half_eq⟩

theorem w_eq : w ^ 2 - w + 6 = 0 := by
  apply RingOfIntegers.ext
  exact half_eq

private def incl : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
private def emb : Fin 2 → (D →ₐ[ℚ] ℂ) :=
  ![incl.comp D.val, incl.comp (t.toAlgHom.comp D.val)]

private theorem emb_ne : emb 0 ≠ emb 1 := by
  intro h
  have he : incl d = incl (t d) := DFunLike.congr_fun h rad
  exact d_ne_neg ((incl.injective he).trans t_action)

private def embeddings : Fin 2 ≃ (D →ₐ[ℚ] ℂ) := by
  refine Equiv.ofBijective emb ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (emb_ne h).elim
    · exact (emb_ne h.symm).elim
    · rfl
  · rw [Fintype.card_fin, AlgHom.card, degree_D]

private theorem emb_rad0 : embeddings 0 rad = incl d := rfl
private theorem emb_rad1 : embeddings 1 rad = -incl d := by
  change incl (t d) = _
  rw [t_action, map_neg]

private theorem emb_sq : incl d ^ 2 = -23 := by
  rw [← map_pow, d_sq, map_neg, map_ofNat]

private theorem disc_complex :
    algebraMap ℚ ℂ (Algebra.discr ℚ (fun i : Fin 2 ↦ half ^ i.val)) = -23 := by
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ _ embeddings]
  have h (i j : Fin 2) :
      Algebra.embeddingsMatrixReindex ℚ ℂ (fun k : Fin 2 ↦ half ^ k.val)
        embeddings i j = embeddings j half ^ i.val := map_pow (embeddings j) half i.val
  rw [Matrix.det_fin_two]
  simp only [h, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  simp only [half, map_div₀, map_add,
    map_one, map_ofNat, emb_rad0, emb_rad1]
  linear_combination emb_sq

theorem disc_w : Algebra.discr ℤ (fun i : Fin 2 ↦ w ^ i.val) = -23 := by
  let v : Fin 2 → 𝓞 D := fun i ↦ w ^ i.val
  let u : Fin 2 → D := fun i ↦ half ^ i.val
  have hm : (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
      Algebra.traceMatrix ℚ u := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    have ht := Algebra.trace_localization (Rₘ := ℚ) (Sₘ := D) ℤ (nonZeroDivisors ℤ) (v i * v j)
    exact ht.symm
  have h : algebraMap ℤ ℚ (Algebra.discr ℤ v) = Algebra.discr ℚ u := by
    rw [Algebra.discr_def, RingHom.map_det, hm, Algebra.discr_def]
  apply IsFractionRing.injective ℤ ℚ
  change algebraMap ℤ ℚ (Algebra.discr ℤ v) = _
  rw [h]
  apply (algebraMap ℚ ℂ).injective
  simpa only [map_neg, map_ofNat] using disc_complex

theorem basis_w :
    LinearIndependent ℤ (fun i : Fin 2 ↦ w ^ i.val) ∧
      Submodule.span ℤ (Set.range (fun i : Fin 2 ↦ w ^ i.val)) = ⊤ := by
  let v : Fin 2 → 𝓞 D := fun i ↦ w ^ i.val
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 D) ((RingOfIntegers.rank D).trans degree_D)
  refine b.is_basis_iff_det.mpr ?_
  rw [Basis.det_apply]
  have hs : Squarefree (-23 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  apply hs
  rw [← disc_w]
  refine ⟨Algebra.discr ℤ b, ?_⟩
  have hd := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  rw [Basis.toMatrix_map_vecMul, pow_two] at hd
  exact hd

def basis : Basis (Fin 2) ℤ (𝓞 D) := Basis.mk basis_w.1 basis_w.2.ge

theorem discr_D : NumberField.discr D = -23 := by
  rw [← NumberField.discr_eq_discr D basis]
  simpa only [basis, Basis.coe_mk] using disc_w

theorem coords (z : 𝓞 D) : ∃ a b : ℤ, z = (a : 𝓞 D) + b*w := by
  refine ⟨basis.repr z 0, basis.repr z 1, ?_⟩
  have he (i : Fin 2) : basis i = w ^ i.val := by simp [basis]
  simpa [Fin.sum_univ_two, he, zsmul_eq_mul] using (basis.sum_repr z).symm

theorem norm_formula (a b : ℤ) : Algebra.norm ℤ ((a : 𝓞 D) + b*w) = a^2+a*b+6*b^2 := by
  apply IsFractionRing.injective ℤ ℚ
  rw [← Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Sₘ := D)]
  apply (algebraMap ℚ ℂ).injective
  rw [Algebra.norm_eq_prod_embeddings, ← Equiv.prod_comp embeddings, Fin.prod_univ_two]
  have hw : algebraMap (𝓞 D) D w = half := rfl
  simp only [map_add, map_mul, map_intCast, map_pow, map_ofNat, hw, half, map_div₀, map_one,
    emb_rad0, emb_rad1, algebraMap_int_eq, Int.coe_castRingHom]
  linear_combination -(b : ℂ)^2 / 4 * emb_sq

end
end Level23.Artin.CubicInduction
