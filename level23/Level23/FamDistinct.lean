module
public import Level23.FamSystem

/-!
The normalized levels distinguish actual cubic fields, quadratic subfields,
normal closures, prime Fourier data and holomorphic functions simultaneously.
No choice of an identification between spaces of modular forms is required.
-/
@[expose] public section
open NumberField Polynomial
namespace Level23.Artin.CubicFamily
noncomputable section

variable {m n : Parameter}

/-- An isomorphism of the cubic fields identifies their normal closures. -/
theorem splitting_of_equiv (e : Geom.F m ≃ₐ[ℚ] Geom.F n) : Nonempty (L m ≃ₐ[ℚ] L n) := by
  let ι : Geom.F n →ₐ[ℚ] L n := AdjoinRoot.liftAlgHom (poly n) (Algebra.ofId ℚ (L n))
    (labels n 0) (by
      change aeval (labels n 0 : L n) (poly n) = 0
      simpa [poly] using equation n 0)
  let φ := ι.comp e.toAlgHom
  let x : L n := φ (AdjoinRoot.root (poly m))
  have hx : aeval x (poly m) = 0 := by
    dsimp only [x]
    have hroot : aeval (AdjoinRoot.root (poly m)) (poly m) = 0 :=
      (AdjoinRoot.aeval_eq (f := poly m) (poly m)).trans AdjoinRoot.mk_self
    rw [aeval_algHom_apply,hroot,map_zero]
  have hm : (poly m).Monic := by rw [poly,sub_sub]; apply monic_X_pow_sub; compute_degree!
  have hsplit : Splits ((poly m).map (algebraMap ℚ (L n))) := by
    rw [minpoly.eq_of_irreducible_of_monic (irreducible m) hx hm]
    exact Normal.splits inferInstance x
  let ρ : L m →ₐ[ℚ] L n := Polynomial.IsSplittingField.lift (L m) (poly m) hsplit
  have h : Function.Surjective ρ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=ρ.toLinearMap)
      ((CubicFamily.degree m).trans (CubicFamily.degree n).symm)).mp ρ.injective
  exact ⟨AlgEquiv.ofBijective ρ ⟨ρ.injective,h⟩⟩

theorem disc_squarefree (m : Parameter) : Squarefree (disc m) := by
  obtain ⟨_,_,h⟩ := normalized_discr m
  exact h

theorem disc_root (m : Parameter) :
    ∃ x : E m, x^2 = algebraMap ℚ (E m) (disc m : ℚ) := by
  obtain ⟨_,he,_⟩ := normalized_discr m
  obtain ⟨w,hw⟩ := Lattice.half_exists m he
  refine ⟨(algebraMap (𝓞 (E m)) (E m)) (2*w-1),?_⟩
  rw [← map_pow,hw,map_intCast,map_intCast]

theorem level_of_equiv (e : E m ≃ₐ[ℚ] E n) : level m = level n := by
  obtain ⟨x,hx⟩ := disc_root m
  obtain ⟨y,hy⟩ := disc_root n
  apply Int.natAbs_eq_iff_associated.mpr
  apply (disc_squarefree m).associated_of_isSquare_mul (disc_squarefree n)
  rw [← Rat.isSquare_intCast_iff,Int.cast_mul]
  apply CubicSquareclasses.isSquare_mul_of_quadratic (quadratic n)
    (by exact_mod_cast Lattice.discr_negative m) (by exact_mod_cast Lattice.discr_negative n) (e x) y
  · rw [← map_pow,hx,e.commutes]
  · exact hy

/-- At every prime, including the primes of the index, the coefficient 1
identifies exactly the ramification locus. -/
theorem level_prime (m : Parameter) {p : ℕ} (hp : p.Prime) :
    p ∣ level m ↔ fourier m (disc m) p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [level, ← det_zero m (disc m) p, fourier_prime m _ hp,detTerm]
  by_cases h : code m (disc m) p = 2
  · simp [h]
  rw [ite_eq_right h]
  split <;> simp <;> omega

theorem level_of_prime_coefficients
    (h : ∀ p : ℕ, p.Prime → fourier m (disc m) p = fourier n (disc n) p) :
    level m = level n := by
  have hsq (r : Parameter) : Squarefree (level r) :=
    Int.squarefree_natAbs.mpr (disc_squarefree r)
  have he : (level m).primeFactors = (level n).primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero (level_pos m).ne',
      Nat.mem_primeFactors_of_ne_zero (level_pos n).ne']
    exact and_congr_right fun hp => by rw [level_prime m hp, level_prime n hp,h p hp]
  exact (Nat.prod_primeFactors_of_squarefree (hsq m)).symm.trans
    (he ▸ Nat.prod_primeFactors_of_squarefree (hsq n))

theorem level_of_eq_form (h : formFun m = formFun n) : level m = level n := by
  apply level_of_prime_coefficients
  intro p _
  have he := theta_qexpansion m (disc m) p
  rw [← show formFun m = theta m (disc m) from rfl, h, formFun,theta_qexpansion] at he
  exact_mod_cast he.symm

/-- A single sequence simultaneously separates all these invariants. -/
theorem distinct_systems :
    ∃ f : ℕ → Parameter, StrictMono (fun i => level (f i)) ∧
      ∀ i j, i ≠ j →
        ¬ Nonempty (Geom.F (f i) ≃ₐ[ℚ] Geom.F (f j)) ∧
        ¬ Nonempty (E (f i) ≃ₐ[ℚ] E (f j)) ∧
        ¬ Nonempty (L (f i) ≃ₐ[ℚ] L (f j)) ∧
        (∃ p : ℕ, p.Prime ∧ fourier (f i) (disc (f i)) p ≠ fourier (f j) (disc (f j)) p) ∧
        formFun (f i) ≠ formFun (f j) := by
  choose step hv using levels_unbounded
  let f := Nat.rec (motive:= fun _ => Parameter) (step 0) (fun _ m => step (level m))
  have hmono : StrictMono (fun i => level (f i)) :=
    strictMono_nat_of_lt_succ fun i => hv (level (f i))
  refine ⟨f,hmono,fun i j hij => ?_⟩
  have h : level (f i) ≠ level (f j) := hmono.injective.ne hij
  have hE : ¬ Nonempty (E (f i) ≃ₐ[ℚ] E (f j)) := fun ⟨e⟩ => h (level_of_equiv e)
  have hL : ¬ Nonempty (L (f i) ≃ₐ[ℚ] L (f j)) :=
    fun ⟨e⟩ => hE (equiv_of_splitting_equiv _ _ e)
  refine ⟨fun ⟨e⟩ => hL (splitting_of_equiv e),hE,hL,?_,fun he => h (level_of_eq_form he)⟩
  by_contra! h'
  exact h (level_of_prime_coefficients h')

end
end Level23.Artin.CubicFamily
