module
public import Level23.FamLatticeBinary

/-!
The squarefree part of the polynomial discriminant is the signed
discriminant of the quadratic resolvent. We descend the integral
half-translate from the normal closure and exhibit a full integral basis.
-/
@[expose] public section
open NumberField Module
open scoped ComplexConjugate nonZeroDivisors
namespace Level23.Artin.CubicFamily.Lattice
noncomputable section

section Quadratic

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable (hK : finrank ℚ K = 2)
include hK

/-- The nonzero square root of a negative rational changes sign under
conjugation. We use positivity of the norm to exclude the other sign. -/
theorem conjugate_negative {D : ℤ} (hD : D < 0) (x : 𝓞 K) (hx : x^2 = (D : 𝓞 K)) :
    conj (z K x) = -z K x := by
  have hc : z K x ^ 2 = (D : ℂ) := by
    simpa [z] using congrArg (z K) hx
  have he : conj (z K x)^2 = z K x ^ 2 := by rw [← map_pow,hc,map_intCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · have hn := norm_complex K hK x
    rw [h,← sq,hc] at hn
    exact (hD.not_ge ((Int.cast_injective hn : Algebra.norm ℤ x = D) ▸
      norm_nonnegative K hK x)).elim
  · exact h

theorem half_discr {D : ℤ} (hD : D < 0) (w : 𝓞 K)
    (hw : (2*w-1)^2 = (D : 𝓞 K)) : Algebra.discr ℤ ![1,w] = D := by
  have hz : z K (2*w-1) = 2*z K w - 1 := by simp only [z,map_sub,map_mul,map_ofNat,map_one]
  have hs : (2*z K w-1)^2 = (D : ℂ) := by
    simpa only [z,map_sub,map_mul,map_ofNat,map_one,map_pow,map_intCast] using congrArg (z K) hw
  have h := conjugate_negative hK hD _ hw
  rw [hz,map_sub,map_mul,map_ofNat,map_one] at h
  have he : conj (z K w) = 1 - z K w := by linear_combination h / 2
  apply Int.cast_injective (α := ℂ)
  rw [discr_complex K hK]
  change (z K 1 * conj (z K w) - z K w * conj (z K 1))^2 = _
  rw [show z K 1 = 1 by simp [z],he,map_one]
  linear_combination hs

theorem integral_basis_of_half {D : ℤ} (hD : D < 0) (hs : Squarefree D) (w : 𝓞 K)
    (hw : (2*w-1)^2 = (D : 𝓞 K)) :
    ∃ b : Basis (Fin 2) ℤ (𝓞 K), ⇑b = ![1,w] := by
  let v : Fin 2 → 𝓞 K := ![1,w]
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hK)
  have hb : LinearIndependent ℤ v ∧ Submodule.span ℤ (Set.range v) = ⊤ := by
    refine b.is_basis_iff_det.mpr ?_
    rw [Basis.det_apply]
    apply hs
    rw [← half_discr hK hD w hw]
    refine ⟨Algebra.discr ℤ b, ?_⟩
    have hd := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
    rw [Basis.toMatrix_map_vecMul,pow_two] at hd
    exact hd
  exact ⟨Basis.mk hb.1 hb.2.ge, Basis.coe_mk _ _⟩

end Quadratic

variable (m : Parameter) {a D : ℤ}

theorem negative (he : a ^ 2 * D = Δ m) : D < 0 := by
  have hn := discriminant_neg m
  unfold discriminant at hn
  have hd : Δ m < 0 := by unfold Δ; exact_mod_cast hn
  by_contra! h
  exact hd.not_ge (he ▸ mul_nonneg (sq_nonneg a) h)

theorem half_exists (he : a ^ 2 * D = Δ m) :
    ∃ w : 𝓞 (E m), (2*w - 1)^2 = (D : 𝓞 (E m)) := by
  obtain ⟨x,y,hx,_,hy⟩ := normalized_generator m he
  have hx' : (x : L m)^2 = (D : L m) := by
    simpa using congrArg (algebraMap (𝓞 (L m)) (L m)) hx
  have hxE : (x : L m) ∈ E m := mem_E_of_square m (a := (D : ℚ)) (by simpa using hx')
  have hy' : 2 * (y : L m) = 1 + (x : L m) := by
    simpa only [map_mul,map_add,map_ofNat,map_one] using! congrArg (algebraMap (𝓞 (L m)) (L m)) hy
  have hyE : (y : L m) ∈ E m := by
    have hy'' : (y : L m) = (1 + (x : L m))/2 := by linear_combination hy' / 2
    rw [hy'']
    exact (E m).div_mem ((E m).add_mem (E m).one_mem hxE) (by norm_num)
  let t : E m := ⟨y,hyE⟩
  have ht : IsIntegral ℤ t := (isIntegral_algebraMap_iff (B := L m)).mp y.isIntegral_coe
  let w : 𝓞 (E m) := ⟨t,ht⟩
  refine ⟨w,?_⟩
  apply IsFractionRing.injective (𝓞 (E m)) (E m)
  apply (E m).val.injective
  simp only [map_pow,map_sub,map_mul,map_ofNat,map_one,map_intCast]
  change (2 * (y : L m) - 1)^2 = _
  rw [hy',add_sub_cancel_left,hx']

/-- The normalized conductor parameter is the actual signed field
discriminant, even at primes dividing the index of the polynomial order. -/
theorem discriminant_eq (he : a ^ 2 * D = Δ m) (hs : Squarefree D) :
    NumberField.discr (E m) = D := by
  have := imaginary m
  obtain ⟨w,hw⟩ := half_exists m he
  obtain ⟨b,hb⟩ := integral_basis_of_half (quadratic m) (negative m he) hs w hw
  rw [← NumberField.discr_eq_discr (E m) b,hb,half_discr (quadratic m) (negative m he) w hw]

theorem discr_negative : NumberField.discr (E m) < 0 := by
  obtain ⟨a,D,he,hs,_⟩ := conductor_all m
  rw [discriminant_eq m he hs]
  exact negative m he

theorem conductor_discr : IsArtinConductor (rep m) (NumberField.discr (E m)).natAbs := by
  obtain ⟨a,D,he,hs,hc⟩ := conductor_all m
  rwa [discriminant_eq m he hs]

end
end Level23.Artin.CubicFamily.Lattice
