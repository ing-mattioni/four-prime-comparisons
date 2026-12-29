module
public import Level23.Artin

/-! Complex conjugation on the splitting field, and on the absolute
representation. A square root of −23 prevents any real embedding, so
the nonidentity involution acts by a transposition on the three roots. -/

@[expose] public section

open NumberField Polynomial
open scoped ComplexConjugate

namespace Level23.Artin

private theorem exists_conjugation {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
    (ι : L →ₐ[ℚ] ℂ) : ∃ c : Gal(L/ℚ), ∀ x, ι (c x) = conj (ι x) := by
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    ι.toRingHom (ComplexEmbedding.conjugate ι.toRingHom) (RingHom.ext_rat _ _)
  exact ⟨σ.symm, fun x ↦ DFunLike.congr_fun hσ x⟩

private theorem involution_fixed :
    ∀ s : S, s ≠ 1 → s * s = 1 →
      (Finset.univ.filter (fun i ↦ s i = i)).card = 1 := by
  decide +kernel

/-- A complex conjugation fixes exactly one of the cubic's three roots. -/
theorem conjugation_fixed (ι : K →ₐ[ℚ] ℂ) {c : G} (hc : ∀ x, ι (c x) = conj (ι x)) :
    (Finset.univ.filter (fun i ↦ perm c i = i)).card = 1 := by
  have hc' : ComplexEmbedding.IsConj ι.toRingHom c :=
    RingHom.ext fun x ↦ (hc x).symm
  have hn : c ≠ 1 := by
    apply (ComplexEmbedding.isConj_ne_one_iff hc').mpr
    intro hr
    have hd := congrArg (hr.embedding.comp (algebraMap (𝓞 K) K)) disc
    rw [map_pow, map_neg, map_ofNat] at hd
    exact absurd hd (ne_of_gt (lt_of_lt_of_le (by norm_num : (-23 : ℝ) < 0) (sq_nonneg _)))
  have hs : c * c = 1 := AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply hc')
  apply involution_fixed
  · exact fun h ↦ hn (perm_bij.1 (h.trans (map_one perm).symm))
  · rw [← map_mul, hs, map_one]

/-- Oddness, trace and characteristic polynomial of complex conjugation
on the two-dimensional complex representation. -/
theorem conjugation_action (ι : K →ₐ[ℚ] ℂ) {c : G} (hc : ∀ x, ι (c x) = conj (ι x)) :
    LinearMap.trace ℂ V (rho c) = 0 ∧ LinearMap.det (rho c) = -1 ∧
      (rho c).charpoly = X ^ 2 - 1 := by
  have hf := conjugation_fixed ι hc
  let M := (Int.castRingHom ℂ).mapMatrix (std (perm c))
  have ht : M.trace = 0 := by
    change ((std (perm c)).map (Int.castRingHom ℂ)).trace = 0
    rw [← AddMonoidHom.map_trace, std_trace, hf]
    simp
  have hd : M.det = -1 := by
    unfold M
    rw [← RingHom.map_det, std_det, ite_eq_left hf]
    simp
  change LinearMap.trace ℂ V M.toLin' = 0 ∧ LinearMap.det M.toLin' = -1 ∧
    M.toLin'.charpoly = X ^ 2 - 1
  rw [Matrix.trace_toLin'_eq, LinearMap.det_toLin', Matrix.charpoly_toLin',
    Matrix.charpoly_fin_two, ht, hd]
  simp [sub_eq_add_neg]

/-- Each complex embedding of the splitting field induces such an element. -/
theorem complex_place (ι : K →ₐ[ℚ] ℂ) :
    ∃ c : G, (∀ x, ι (c x) = conj (ι x)) ∧ LinearMap.trace ℂ V (rho c) = 0 ∧
      LinearMap.det (rho c) = -1 ∧ (rho c).charpoly = X ^ 2 - 1 := by
  obtain ⟨c, hc⟩ := exists_conjugation ι
  exact ⟨c, hc, conjugation_action ι hc⟩

/-- For every embedding of the algebraic closure, complex conjugation
has eigenvalues +1 and −1 on the absolute representation as well. -/
theorem absolute_complex_place (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    ∃ c : Absolute, (∀ x, ι (c x) = conj (ι x)) ∧ LinearMap.trace ℂ V (absoluteRho c) = 0 ∧
      LinearMap.det (absoluteRho c) = -1 ∧ (absoluteRho c).charpoly = X ^ 2 - 1 := by
  have : IsGalois ℚ (AlgebraicClosure ℚ) := {}
  obtain ⟨c,hc⟩ := exists_conjugation ι
  refine ⟨c, hc, conjugation_action (ι.comp embedding) (c := restriction c) ?_⟩
  let : Algebra K (AlgebraicClosure ℚ) := embedding.toAlgebra
  intro x
  exact (congrArg ι (AlgEquiv.restrictNormal_commutes c K x)).trans (hc _)

end Level23.Artin
