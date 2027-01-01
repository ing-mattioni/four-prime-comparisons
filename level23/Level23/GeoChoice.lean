module
public import Level23.GeoPadic

/-! Abstract field identifications with a prescribed action on the coefficient field.
The comparison with ℂ is purely algebraic. -/
@[expose] public section

open Cardinal
namespace Level23.LineB

/-- Two algebraically closed fields of cardinality continuum are isomorphic
over any common countable subfield, with the given algebra structures. -/
theorem algEquiv_of_continuum (E : Type*) [Field E] (K L : Type)
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] [Algebra E K] [Algebra E L]
    (hE : #E ≤ ℵ₀) (hK : #K = 𝔠) (hL : #L = 𝔠) : Nonempty (K ≃ₐ[E] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis E L
  have hs' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _
    hs hE (hK ▸ aleph0_lt_continuum : ℵ₀ < #K)
  have ht' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _
    ht hE (hL ▸ aleph0_lt_continuum : ℵ₀ < #L)
  simp only [lift_id, hK] at hs'
  simp only [lift_id, hL] at ht'
  have hst : #s = #t := hs'.symm.trans ht'
  obtain ⟨e⟩ := Cardinal.eq.mp hst
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let f := hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv E e).trans ht.1.aevalEquiv)
  refine ⟨{ IsAlgClosure.equivOfEquiv K L f.toRingEquiv with commutes' := ?_ }⟩
  intro a
  exact (IsAlgClosure.equivOfEquiv_algebraMap K L f.toRingEquiv
    (algebraMap E _ a)).trans (congrArg (algebraMap _ L) (f.commutes a))

/-- The comparison can identify *any prescribed pair* of embeddings of a
number field, including the chosen coefficient place at ℓ. -/
theorem exists_padicAlgCl_equiv {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ : E →+* ℂ) (j : E →+* PadicAlgCl ℓ) :
    ∃ σ : PadicAlgCl ℓ ≃+* ℂ, ∀ a, σ (j a) = τ a := by
  let := j.toAlgebra
  let := τ.toAlgebra
  have hE : #E ≤ ℵ₀ := by
    simpa using Algebra.IsAlgebraic.lift_cardinalMk_le_max ℚ E
  obtain ⟨σ⟩ := algEquiv_of_continuum E (PadicAlgCl ℓ) ℂ hE (mk_padicAlgCl ℓ) mk_complex
  exact ⟨σ.toRingEquiv, σ.commutes⟩

private theorem closure_equiv (F K : Type*) [Field F] [Field K] [Algebra F K] [IsAlgClosure F K] :
    Nonempty (K ≃ₐ[F] AlgebraicClosure F) :=
  ⟨IsAlgClosure.equiv F _ _⟩

/-- An algebraic closure of ℚ is also an algebraic closure of each of its
intermediate fields. The comparison fixes every element of that field. -/
theorem closure_equiv_over (F : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    Nonempty (AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure F) := by
  let : IsAlgClosure F (AlgebraicClosure ℚ) :=
    { isAlgClosed := inferInstance
      isAlgebraic := Algebra.IsAlgebraic.extendScalars (algebraMap ℚ F).injective }
  exact closure_equiv F _

end Level23.LineB
