module

public import Level23.IntegralRoots

/-!
The degree-three field and its integral power basis. We compute the discriminant
by transporting the Vandermonde calculation from the splitting field. Its
squarefreeness forces the change-of-basis determinant over ℤ to be a unit.
-/

@[expose] public section

noncomputable section
open Polynomial NumberField Module OMA.S_mo_317088

namespace Level23.CubicField

instance cubic_irreducible : Fact (Irreducible cubic) := ⟨OMA_Helpers.irr⟩

/-- The non-normal cubic field ℚ[X]/(X³ − X − 1). -/
abbrev F := AdjoinRoot cubic

theorem degree : finrank ℚ F = 3 :=
  (AdjoinRoot.powerBasis OMA_Helpers.irr.ne_zero).finrank.trans OMA_Helpers.deg

theorem root_eq : AdjoinRoot.root cubic ^ 3 - AdjoinRoot.root cubic - 1 = 0 := by
  have h : AdjoinRoot.mk cubic (X ^ 3 - X - 1) = 0 := AdjoinRoot.mk_self
  simpa only [map_sub, map_pow, map_one, AdjoinRoot.mk_X] using h

/-- The distinguished integral generator. -/
def α : 𝓞 F :=
  ⟨AdjoinRoot.root cubic, X ^ 3 - X - 1,
    by rw [sub_sub]; apply monic_X_pow_sub; compute_degree!,
    by simpa using root_eq⟩

theorem minpoly_α : minpoly ℤ α = X ^ 3 - X - 1 := by
  refine eq_of_monic_of_associated (minpoly.monic α.isIntegral)
    (by rw [sub_sub]; apply monic_X_pow_sub; compute_degree!) ?_
  apply (minpoly.irreducible α.isIntegral).associated_of_dvd
    (X_pow_sub_X_sub_one_irreducible (n := 3) (by decide))
  apply minpoly.isIntegrallyClosed_dvd α.isIntegral
  simp only [map_sub, map_pow, map_one, aeval_X]
  apply RingOfIntegers.ext
  exact root_eq

private def incl : Artin.K →ₐ[ℚ] ℂ := IsAlgClosed.lift

private def emb (i : Fin 3) : F →ₐ[ℚ] ℂ :=
  AdjoinRoot.liftAlgHom cubic (Algebra.ofId ℚ ℂ) (incl (Artin.roots i)) (by
    change aeval (incl (Artin.roots i)) cubic = 0
    simpa [cubic] using congrArg incl (Artin.root_eq i))

private theorem emb_root (i : Fin 3) :
    emb i (AdjoinRoot.root cubic) = incl (Artin.roots i) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private def embeddings : Fin 3 ≃ (F →ₐ[ℚ] ℂ) := by
  refine Equiv.ofBijective emb ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i j h
    apply Artin.roots.injective
    apply Subtype.ext
    apply incl.injective
    change incl (Artin.roots i) = incl (Artin.roots j)
    rw [← emb_root, ← emb_root, h]
  · rw [Fintype.card_fin, AlgHom.card, degree]

private theorem disc_complex :
    algebraMap ℚ ℂ (Algebra.discr ℚ (fun i : Fin 3 ↦ AdjoinRoot.root cubic ^ i.val)) = -23 := by
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ _ embeddings]
  have h (i j : Fin 3) :
      Algebra.embeddingsMatrixReindex ℚ ℂ (fun k : Fin 3 ↦ AdjoinRoot.root cubic ^ k.val)
        embeddings i j = incl (Artin.roots j) ^ i.val := by
    change emb j (AdjoinRoot.root cubic ^ i.val) = _
    rw [map_pow, emb_root]
  have hΔ := congrArg (fun z : 𝓞 Artin.K ↦ incl ((algebraMap (𝓞 Artin.K) Artin.K) z)) Artin.disc
  simp only [Artin.delta, map_pow, map_mul, map_sub, map_neg, map_ofNat] at hΔ
  rw [Matrix.det_fin_three]
  simp only [h, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have hh (i : Fin 3) : algebraMap (𝓞 Artin.K) Artin.K (Artin.root i) = Artin.roots i := rfl
  simp only [hh] at hΔ
  rw [← hΔ]
  ring


/-- Discriminant of the integral family (1, α, α²). -/
theorem disc_powers :
    Algebra.discr ℤ (fun i : Fin 3 ↦ α ^ i.val) = -23 := by
  let v : Fin 3 → 𝓞 F := fun i ↦ α ^ i.val
  let u : Fin 3 → F := fun i ↦ AdjoinRoot.root cubic ^ i.val
  have hm : (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
      Algebra.traceMatrix ℚ u := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    have ht := Algebra.trace_localization (Rₘ := ℚ) (Sₘ := F) ℤ (nonZeroDivisors ℤ) (v i * v j)
    exact ht.symm
  have h : algebraMap ℤ ℚ (Algebra.discr ℤ v) = Algebra.discr ℚ u := by
    rw [Algebra.discr_def, RingHom.map_det, hm, Algebra.discr_def]
  apply IsFractionRing.injective ℤ ℚ
  change algebraMap ℤ ℚ (Algebra.discr ℤ v) = _
  rw [h]
  apply (algebraMap ℚ ℂ).injective
  simpa only [map_neg, map_ofNat] using disc_complex

/-- For this power family the index in any integral basis has unit determinant. -/
theorem powers_basis :
    LinearIndependent ℤ (fun i : Fin 3 ↦ α ^ i.val) ∧
      Submodule.span ℤ (Set.range (fun i : Fin 3 ↦ α ^ i.val)) = ⊤ := by
  let v : Fin 3 → 𝓞 F := fun i ↦ α ^ i.val
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 F) ((RingOfIntegers.rank F).trans degree)
  refine b.is_basis_iff_det.mpr ?_
  rw [Basis.det_apply]
  have hs : Squarefree (-23 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  apply hs
  rw [← disc_powers]
  refine ⟨Algebra.discr ℤ b, ?_⟩
  have hd := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  rw [Basis.toMatrix_map_vecMul, pow_two] at hd
  exact hd

/-- The signed discriminant of the cubic field itself. -/
theorem discr_F : NumberField.discr F = -23 := by
  let b := Basis.mk powers_basis.1 powers_basis.2.ge
  rw [← NumberField.discr_eq_discr F b]
  simpa only [b, Basis.coe_mk] using disc_powers

theorem adjoin_α : Algebra.adjoin ℤ {α} = ⊤ := by
  apply top_unique
  change ⊤ ≤ (Algebra.adjoin ℤ {α}).toSubmodule
  rw [← powers_basis.2]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton α)) _

theorem exponent_α : RingOfIntegers.exponent α = 1 :=
  RingOfIntegers.exponent_eq_one_iff.mpr adjoin_α

theorem good (p : ℕ) [hp : Fact p.Prime] : ¬ p ∣ RingOfIntegers.exponent α := by
  rw [exponent_α]
  exact hp.out.not_dvd_one

end Level23.CubicField
