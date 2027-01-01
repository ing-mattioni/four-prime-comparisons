module
public import Level23.FamSystem

/-! Units of the imaginary quadratic resolvent. For a unit u the
discriminant of (1,u) is at least −4 by the norm formula. But the field
discriminant is at most −7. Thus (1,u) has discriminant zero and u = ±1. -/
@[expose] public section
open NumberField NumberField.Units
open scoped Classical ComplexConjugate
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open _root_.Level23.Artin.CubicFamily.Lattice
variable (m : Parameter)

theorem quadratic_unit_rank : NumberField.Units.rank (E m) = 0 := by
  let _ := imaginary m
  rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero]
  have hc := IsTotallyComplex.finrank (E m)
  rw [quadratic] at hc
  omega

theorem quadratic_regulator : regulator (E m) = 1 := by
  let _ : IsEmpty (Fin (NumberField.Units.rank (E m))) := by
    rw [quadratic_unit_rank]
    infer_instance
  let _ := (equivFinRank (E m)).symm.isEmpty
  rw [regulator_eq_det',Matrix.det_isEmpty,abs_one]

theorem quadratic_units (u : (𝓞 (E m))ˣ) : u = 1 ∨ u = -1 := by
  let _ := imaginary m
  let x := u.val
  have hn : Algebra.norm ℤ x = 1 := by
    rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with h|h
    · exact h
    · have hpos := norm_nonnegative (E m) (quadratic m) u.val
      omega
  let v : Fin 2 → 𝓞 (E m) := ![1,x]
  have hd : Algebra.discr ℤ v = 0 := by
    have hl := discr_formula (E m) (quadratic m) v
    change cross (E m) 1 x ^ 2 - 4 * Algebra.norm ℤ 1 * Algebra.norm ℤ x = _ at hl
    rw [hn,map_one] at hl
    let b := Module.finBasisOfFinrankEq ℤ (𝓞 (E m)) ((RingOfIntegers.rank (E m)).trans (quadratic m))
    have he := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
    rw [Module.Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr] at he
    have hneg : NumberField.discr (E m) ≤ -7 := by
      have hh := level_mod_eight m (normalized_discr m).choose_spec.1
      change (NumberField.discr (E m)).natAbs % 8 = 7 at hh
      have := discr_negative m
      omega
    by_cases hz : (b.toMatrix v).det = 0
    · rw [he,hz]
      ring
    have hpos : (b.toMatrix v).det ^ 2 > 0 := sq_pos_of_ne_zero hz
    nlinarith [sq_nonneg (cross (E m) 1 x)]
  have he := discr_complex (E m) (quadratic m) v
  change _ = (z (E m) 1 * conj (z (E m) x) - z (E m) x * conj (z (E m) 1))^2 at he
  rw [hd,Int.cast_zero,show z (E m) 1 = 1 by simp [z],map_one,one_mul,mul_one] at he
  have hc := sub_eq_zero.mp (sq_eq_zero_iff.mp he.symm)
  have hz := norm_complex (E m) (quadratic m) x
  rw [hn,Int.cast_one,hc,← sq] at hz
  have hx : x^2 = 1 := by
    apply IsFractionRing.injective (𝓞 (E m)) (E m)
    apply (emb (E m)).injective
    rw [map_pow,map_one,map_pow,map_one]
    exact hz.symm
  rcases sq_eq_one_iff.mp hx with h|h
  · exact .inl (Units.ext h)
  · exact .inr (Units.ext h)

theorem quadratic_torsion : torsionOrder (E m) = 2 := by
  have hf : Function.Injective (fun x : torsion (E m) => decide (x.val = 1)) := by
    intro x y he
    apply Subtype.ext
    rcases quadratic_units m x.val with hx|hx <;>
      rcases quadratic_units m y.val with hy|hy <;> simp [hx,hy] at he ⊢
  have h := Nat.card_le_card_of_injective _ hf
  change torsionOrder (E m) ≤ Nat.card Bool at h
  rw [Nat.card_eq_fintype_card,Fintype.card_bool] at h
  have h₂ := even_iff_two_dvd.mp (even_torsionOrder (E m))
  exact Nat.le_antisymm h (Nat.le_of_dvd (torsionOrder_pos _) h₂)

end
end Level23.Artin.CubicFamily.Split
