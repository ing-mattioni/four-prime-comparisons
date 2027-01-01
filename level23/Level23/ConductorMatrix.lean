module
public import Level23.ArtinConductor
public import Level23.ComplexPlace

/-!
# Matrix description of the Artin exponent

For comparison with the matrix formulation of the classical weight-one
correspondence we take intersections of kernels, and sum over all lower
groups starting at zero. The change to representation invariants and the
separation of the Swan term are valid in every dimension.
-/

@[expose] public section

open NumberField Module
open scoped MatrixGroups ComplexConjugate Classical
namespace Level23.Artin
noncomputable section

section MatrixFormula

variable {L : Type*} [Field L] [NumberField L] {d : ℕ}

/-- Write the representation in the standard basis as a homomorphism to GL. -/
def asMatrix (r : Representation ℂ Gal(L/ℚ) (Fin d → ℂ)) :
    Gal(L/ℚ) →* GL (Fin d) ℂ :=
  MonoidHom.toHomUnits (LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp r)

@[simp] theorem asMatrix_toLin (r : Representation ℂ Gal(L/ℚ) (Fin d → ℂ))
    (g : Gal(L/ℚ)) : (asMatrix r g).val.toLin' = r g :=
  Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _

/-- Fixed vectors at the indicated lower level in matrix coordinates. -/
def matrixFixed (r : Gal(L/ℚ) →* GL (Fin d) ℂ) (Q : Ideal (𝓞 L)) (i : ℕ) :
    Submodule ℂ (Fin d → ℂ) :=
  ⨅ g ∈ lowerRamification Q i, LinearMap.ker ((r g).val - 1).toLin'

/-- The single sum with inertia at level zero. -/
def matrixExponent (r : Gal(L/ℚ) →* GL (Fin d) ℂ) (Q : Ideal (𝓞 L)) : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (lowerRamification Q i) : ℚ) / Nat.card (lowerRamification Q 0) *
    (d - finrank ℂ (matrixFixed r Q i))

theorem matrixFixed_eq (r : Representation ℂ Gal(L/ℚ) (Fin d → ℂ))
    (Q : Ideal (𝓞 L)) (i : ℕ) :
    matrixFixed (asMatrix r) Q i =
      Representation.invariants (r.comp (lowerRamification Q i).subtype) := by
  ext x
  simp only [matrixFixed, Submodule.mem_iInf, LinearMap.mem_ker, map_sub, Matrix.toLin'_one,
    asMatrix_toLin, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    Representation.mem_invariants]
  exact ⟨fun h g ↦ h g.val g.property, fun h g hg ↦ h ⟨g, hg⟩⟩

/-- Termination of the filtration justifies splitting off the zeroth term
without any convention about infinite support. -/
theorem matrixExponent_eq (r : Representation ℂ Gal(L/ℚ) (Fin d → ℂ))
    (Q : Ideal (𝓞 L)) (h : ∃ n, ∀ i ≥ n, lowerRamification Q i = ⊥) :
    matrixExponent (asMatrix r) Q = artinExponent r Q := by
  let f (i : ℕ) := (Nat.card (lowerRamification Q i) : ℚ) / Nat.card (Q.inertia Gal(L/ℚ)) *
    fixedDefect r (lowerRamification Q i)
  have he : matrixExponent (asMatrix r) Q = ∑ᶠ i, f i := by
    unfold matrixExponent
    apply finsum_congr
    intro i
    have hr : finrank ℂ (matrixFixed (asMatrix r) Q i) ≤ d := by
      simpa using (matrixFixed (asMatrix r) Q i).finrank_le
    simp only [f, fixedDefect, lowerRamification_zero, finrank_pi, Fintype.card_fin]
    rw [← Nat.cast_sub hr, matrixFixed_eq r Q i]
  obtain ⟨n, hn⟩ := h
  have hf (i) (hi : n ≤ i) : f i = 0 := by simp [f, hn i hi]
  have h₀ : f 0 = (fixedDefect r (Q.inertia Gal(L/ℚ)) : ℚ) := by
    have hne : (Nat.card (Q.inertia Gal(L/ℚ)) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.card_pos.ne'
    simp only [f, lowerRamification_zero, div_self hne, one_mul]
  rw [he, artinExponent, ← h₀]
  change ∑ᶠ i, f i = f 0 + ∑ᶠ i, f (i + 1)
  have h₁ : Function.support f ⊆ ↑(Finset.range (n+1)) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_range]
    exact lt_of_not_ge fun h ↦ hi (hf i (by omega))
  have h₂ : Function.support (fun i ↦ f (i+1)) ⊆ ↑(Finset.range n) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_range]
    exact lt_of_not_ge fun h ↦ hi (hf _ (by omega))
  rw [finsum_eq_sum_of_support_subset _ h₁, finsum_eq_sum_of_support_subset _ h₂,
    Finset.sum_range_succ', add_comm]

/-- Passing between a prime containing p and a prime over (p). -/
theorem prime_over_of_mem (p : ℕ) (Q : Ideal (𝓞 L)) (hp : p.Prime) (hQ : Q.IsPrime)
    (hm : (p : 𝓞 L) ∈ Q) :
    Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) := by
  let P := Ideal.span {(p : ℤ)}
  have hP : P.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  have hP0 : P ≠ ⊥ := by simp [P, hp.ne_zero]
  have hPQ : P ≤ Q.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem]
    change algebraMap ℤ (𝓞 L) (p : ℤ) ∈ Q
    simpa using hm
  have hl : Q.LiesOver P := ⟨(hP.isMaximal hP0).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hPQ⟩
  exact ⟨hQ.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hP0 Q), hl⟩

end MatrixFormula

/-- The weight-one exponent identity for every prime ideal containing p. -/
theorem matrixExponent_rho (p : ℕ) (Q : Ideal (𝓞 K)) (hp : p.Prime) (hQ : Q.IsPrime)
    (hm : (p : 𝓞 K) ∈ Q) :
    matrixExponent (asMatrix rho) Q = ((23 : ℕ).factorization p : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hmax, hover⟩ := prime_over_of_mem p Q hp hQ hm
  obtain ⟨h, e⟩ := conductor_23.2 p Q
  exact (matrixExponent_eq rho Q h).trans e.symm

/-- Matrix trace at every complex conjugation, for every ring embedding. -/
theorem matrix_conjugation (τ : K →+* ℂ) (c : G) (hc : ∀ x, τ (c x) = conj (τ x)) :
    (asMatrix rho c).val.trace = 0 := by
  rw [← Matrix.trace_toLin'_eq, asMatrix_toLin]
  exact (conjugation_action (τ.toRatAlgHom) hc).1

end
end Level23.Artin
