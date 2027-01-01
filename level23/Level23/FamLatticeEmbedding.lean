module
public import Level23.ConductorOdd

/-!
# Norms and discriminants of imaginary quadratic lattices

The two embeddings are a conjugate pair. We work integrally before
normalizing by the index of the lattice.
-/
@[expose] public section

namespace Level23.Artin.CubicFamily.Lattice
noncomputable section

open NumberField Module
open scoped ComplexConjugate nonZeroDivisors
variable (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
variable (hK : finrank ℚ K = 2)

def emb : K →ₐ[ℚ] ℂ := IsAlgClosed.lift

def pair : Fin 2 → (K →ₐ[ℚ] ℂ) :=
  ![emb K, (ComplexEmbedding.conjugate (emb K).toRingHom).toRatAlgHom]

def embeddings (h : finrank ℚ K = 2) : Fin 2 ≃ (K →ₐ[ℚ] ℂ) := by
  have hn : pair K 1 ≠ pair K 0 := by
    intro he
    exact IsTotallyComplex.complexEmbedding_not_isReal (emb K).toRingHom
      (ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom he))
  refine Equiv.ofBijective (pair K) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hn hij.symm).elim
    · exact (hn hij).elim
    · rfl
  · rw [Fintype.card_fin, AlgHom.card, h]

def z (x : 𝓞 K) : ℂ := emb K (algebraMap (𝓞 K) K x)

omit [IsTotallyComplex K] in
theorem z_add (x y : 𝓞 K) : z K (x + y) = z K x + z K y := by simp [z]

omit [IsTotallyComplex K] in
theorem z_smul (a : ℤ) (x : 𝓞 K) : z K (a • x) = a * z K x := by simp [z,zsmul_eq_mul]

include hK

theorem norm_complex (x : 𝓞 K) :
    (Algebra.norm ℤ x : ℂ) = z K x * conj (z K x) := by
  have he := Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := K) x
  have h := congrArg (algebraMap ℚ ℂ) he
  rw [Algebra.norm_eq_prod_embeddings, ← Equiv.prod_comp (embeddings K hK),
    Fin.prod_univ_two] at h
  convert h.symm using 1
  simp
  rfl

theorem norm_nonnegative (x : 𝓞 K) : 0 ≤ Algebra.norm ℤ x := by
  have h := norm_complex K hK x
  rw [Complex.mul_conj] at h
  have h' : (Algebra.norm ℤ x : ℝ) = Complex.normSq (z K x) := by
    exact_mod_cast h
  exact_mod_cast (h'.symm ▸ Complex.normSq_nonneg (z K x) : 0 ≤ (Algebra.norm ℤ x : ℝ))

theorem discr_complex (v : Fin 2 → 𝓞 K) :
    (Algebra.discr ℤ v : ℂ) =
      (z K (v 0) * conj (z K (v 1)) - z K (v 1) * conj (z K (v 0)))^2 := by
  let u := (algebraMap (𝓞 K) K) ∘ v
  have hm : (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
      Algebra.traceMatrix ℚ u := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    have ht := Algebra.trace_localization (Rₘ := ℚ) (Sₘ := K) ℤ (nonZeroDivisors ℤ) (v i * v j)
    exact ht.symm
  have h : algebraMap ℤ ℚ (Algebra.discr ℤ v) = Algebra.discr ℚ u := by
    rw [Algebra.discr_def, RingHom.map_det, hm, Algebra.discr_def]
  have hc := congrArg (algebraMap ℚ ℂ) h
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ _ (embeddings K hK),
    Matrix.det_fin_two] at hc
  convert hc using 1
  · simp
  change _ = (z K (v 0) * conj (z K (v 1)) - conj (z K (v 0)) * z K (v 1))^2
  ring

def cross (x y : 𝓞 K) := Algebra.norm ℤ (x+y) - Algebra.norm ℤ x - Algebra.norm ℤ y

theorem discr_formula (v : Fin 2 → 𝓞 K) :
    cross K (v 0) (v 1) ^ 2 - 4 * Algebra.norm ℤ (v 0) * Algebra.norm ℤ (v 1) =
      Algebra.discr ℤ v := by
  apply Int.cast_injective (α := ℂ)
  unfold cross
  push_cast
  rw [discr_complex K hK, norm_complex K hK, norm_complex K hK, norm_complex K hK,
    z_add,map_add]
  ring

theorem norm_formula (x y : 𝓞 K) (a b : ℤ) :
    Algebra.norm ℤ (a • x + b • y) =
      Algebra.norm ℤ x * a^2 + cross K x y * a*b + Algebra.norm ℤ y * b^2 := by
  apply Int.cast_injective (α := ℂ)
  unfold cross
  push_cast
  simp only [norm_complex K hK,z_add,z_smul,map_add,map_mul,map_intCast]
  ring

theorem units_finite : Finite (𝓞 K)ˣ := by
  have h : NumberField.Units.rank K = 0 := by
    unfold NumberField.Units.rank
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero]
    have hc := IsTotallyComplex.finrank K
    omega
  have : IsEmpty (Fin (NumberField.Units.rank K)) := by rw [h]; infer_instance
  apply Finite.of_surjective (fun z : NumberField.Units.torsion K ↦ z.val)
  intro x
  obtain ⟨⟨ζ,e⟩,he,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  exact ⟨ζ,by simpa using he.symm⟩

end
end Level23.Artin.CubicFamily.Lattice
