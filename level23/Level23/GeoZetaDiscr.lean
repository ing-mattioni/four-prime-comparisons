module
public import Level23.GeoZetaCount

/-! The field discriminant of the actual cubic field. The power-basis
matrix determines its square class. The unramified cubic tower bounds
all its valuations, including at the bad primes of the power basis. -/
@[expose] public section
open NumberField Module
open scoped Classical
namespace Level23.Artin.CubicFamily.Geom
noncomputable section

variable (m : Parameter)

theorem power_discriminant :
    Algebra.discr ℚ (fun i : Fin 3 => AdjoinRoot.root (poly m) ^ i.val) = discriminant m := by
  apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ (AlgebraicClosure ℚ) _ (points m)]
  have he (i j : Fin 3) :
      Algebra.embeddingsMatrixReindex ℚ (AlgebraicClosure ℚ)
        (fun k : Fin 3 => AdjoinRoot.root (poly m) ^ k.val)
        (points m) i j = embed m (labels m j) ^ i.val := by
    change point m j (AdjoinRoot.root (poly m) ^ i.val) = _
    rw [map_pow,point_root]
  have h := congrArg (embed m) (d_sq m)
  rw [AlgHom.commutes] at h
  have hd : d m =
      ((labels m 0).val - (labels m 1).val) * ((labels m 1).val - (labels m 2).val) *
      ((labels m 2).val - (labels m 0).val) := rfl
  rw [← h,hd,Matrix.det_fin_three]
  simp only [map_pow,map_sub,map_mul,he,Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one]
  ring

theorem square_class : ∃ t : ℚ, t ^ 2 * (NumberField.discr (F m) : ℚ) = discriminant m := by
  let e := Fintype.equivFinOfCardEq
    ((Module.finrank_eq_card_basis (integralBasis (F m))).symm.trans (finrank m))
  let b := (integralBasis (F m)).reindex e
  let v := fun i : Fin 3 => AdjoinRoot.root (poly m) ^ i.val
  have hd := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  rw [Basis.toMatrix_map_vecMul] at hd
  refine ⟨(b.toMatrix v).det,?_⟩
  have hb : Algebra.discr ℚ b = (NumberField.discr (F m) : ℚ) := by
    unfold b
    rw [Basis.coe_reindex,coe_discr]
    exact Algebra.discr_reindex ℚ (integralBasis (F m)) e
  rw [← hb,← hd]
  exact power_discriminant m

theorem splitting_discriminant :
    (NumberField.discr (L m)).natAbs = level m ^ 3 := by
  have hu := (everywhere_unramified m).1
  have ht : differentIdeal (𝓞 (E m)) (𝓞 (L m)) = ⊤ := by
    by_contra hn
    obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal _ hn
    have hv : Algebra.IsUnramifiedAt (𝓞 (E m)) P :=
      Algebra.unramified_iff_forall.mp hu ⟨P,hP.isPrime⟩
    exact (not_dvd_differentIdeal_iff.mpr hv) (Ideal.dvd_iff_le.mpr h)
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    (E m) (𝓞 (E m)) (L m) (𝓞 (L m)),ht,Ideal.absNorm_top,one_mul,cubic]
  rfl

theorem discr_divides : NumberField.discr (F m) ∣ disc m := by
  let f : F m →ₐ[ℚ] L m := AdjoinRoot.liftAlgHom (poly m) (Algebra.ofId ℚ (L m))
    (labels m 0) (by
      change Polynomial.aeval (labels m 0 : L m) (poly m) = 0
      simpa [poly] using equation m 0)
  let _ := f.toAlgebra
  have _ : IsScalarTower ℚ (F m) (L m) := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have hd : Module.finrank (F m) (L m) = 2 := by
    have he := Module.finrank_mul_finrank ℚ (F m) (L m)
    rw [finrank,degree] at he
    omega
  have hpow : (NumberField.discr (F m)).natAbs ^ 2 ∣ level m ^ 3 := by
    rw [← splitting_discriminant,
      natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      (F m) (𝓞 (F m)) (L m) (𝓞 (L m)),hd]
    exact dvd_mul_left _ _
  have hf := Int.natAbs_ne_zero.mpr (discr_ne_zero (F m))
  have hs : Squarefree (level m) := Int.squarefree_natAbs.mpr (normalized_discr m).choose_spec.2
  rw [← Int.natAbs_dvd_natAbs]
  apply (Nat.factorization_le_iff_dvd hf hs.ne_zero).mp
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hf) (pow_ne_zero _ hs.ne_zero),
    Nat.factorization_pow,Nat.factorization_pow] at hpow
  intro p
  have hp := hpow p
  simp only [Finsupp.smul_apply, smul_eq_mul] at hp
  have := hs.natFactorization_le_one p
  change _ ≤ (level m).factorization p
  omega

theorem field_discriminant : NumberField.discr (F m) = disc m := by
  obtain ⟨a,ha,hs⟩ := normalized_discr m
  have he : (a : ℚ)^2 * (disc m : ℚ) = discriminant m := by
    rw [← Int.cast_pow,← Int.cast_mul,ha]
    simp [Δ,discriminant]
  have hn : (a : ℚ) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
    exact (discriminant_neg m).ne he.symm
  obtain ⟨r,hr⟩ := square_class m
  obtain ⟨z,hz⟩ := discr_divides m
  have hq : IsSquare (z : ℚ) := by
    rw [hz,Int.cast_mul] at he
    refine ⟨r / a,?_⟩
    apply mul_right_cancel₀ (show (NumberField.discr (F m) : ℚ) ≠ 0 by
      exact_mod_cast discr_ne_zero (F m))
    field_simp
    linear_combination he - hr
  obtain ⟨c,rfl⟩ := Rat.isSquare_intCast_iff.mp hq
  have hc : IsUnit c := hs c (by rw [hz]; exact dvd_mul_left _ _)
  rcases Int.isUnit_iff.mp hc with rfl|rfl <;> simpa using hz.symm

theorem signature :
    InfinitePlace.nrRealPlaces (F m) = 1 ∧ InfinitePlace.nrComplexPlaces (F m) = 1 := by
  have ht := InfinitePlace.card_add_two_mul_card_eq_rank (F m)
  rw [finrank] at ht
  have hs := sign_discr (F m)
  rw [field_discriminant,disc,Int.sign_eq_neg_one_of_neg (Lattice.discr_negative m)] at hs
  have h : InfinitePlace.nrComplexPlaces (F m) ≠ 0 := by
    intro he
    rw [he,pow_zero] at hs
    norm_num at hs
  omega

end
end Level23.Artin.CubicFamily.Geom
