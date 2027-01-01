module
public import Level23.FamLatticeCount

/-!
# Ideal-class theta coefficients as representation numbers

Choose a nonzero integral ideal in the inverse class. For any basis of
this ideal the norm divided by its index is an integral binary quadratic
form with the original field discriminant. Its representations account
for the whole ideal class, each ideal contributing one copy of the unit
group. We give an actual equivalence before comparing cardinalities.
-/
@[expose] public section
open NumberField Module
open scoped nonZeroDivisors
namespace Level23.Artin.CubicFamily.Lattice
noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable (J : (Ideal (𝓞 K))⁰) (b : Basis (Fin 2) ℤ J.val)

def basisValues (i : Fin 2) : 𝓞 K := (b i).val

def coords : (ℤ × ℤ) ≃ J.val :=
  (finTwoArrowEquiv ℤ).symm.trans b.equivFun.toEquiv.symm

omit [NumberField K] in
theorem coords_eq (v : ℤ × ℤ) :
    (coords J b v).val = v.1 • basisValues J b 0 + v.2 • basisValues J b 1 := by
  change (b.equivFun.symm ((finTwoArrowEquiv ℤ).symm v)).val = _
  rw [Basis.equivFun_symm_apply,Fin.sum_univ_two]
  rfl

theorem discr_ideal (hK : finrank ℚ K = 2) :
    Algebra.discr ℤ (basisValues J b) = (J.val.absNorm : ℤ)^2 * NumberField.discr K := by
  let e := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hK)
  let v := basisValues J b
  have hd := Algebra.discr_of_matrix_vecMul e (e.toMatrix v)
  rw [Basis.toMatrix_map_vecMul, ← Basis.det_apply, NumberField.discr_eq_discr K] at hd
  have hn : (e.det v).natAbs = J.val.absNorm := Ideal.natAbs_det_basis_change e J.val b
  have he : (e.det v)^2 = (J.val.absNorm : ℤ)^2 :=
    Int.natAbs_eq_iff_sq_eq.mp (by simpa using hn)
  rw [he] at hd
  exact hd

abbrev Reps (A B C : ℤ) (n : ℕ) :=
  {v : ℤ × ℤ // A*v.1^2+B*v.1*v.2+C*v.2^2 = (n:ℤ)}

variable [IsTotallyComplex K]
variable (hK : finrank ℚ K = 2)
include hK

theorem integral_form :
    ∃ A B C : ℤ, 0 < A ∧ B^2 - 4*A*C = NumberField.discr K ∧
    ∀ v : ℤ × ℤ, Algebra.norm ℤ (coords J b v).val =
      (J.val.absNorm : ℤ) * (A*v.1^2+B*v.1*v.2+C*v.2^2) := by
  let v := basisValues J b
  let N := (J.val.absNorm : ℤ)
  have hn : 0 < N := by unfold N; exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
  have dvd (i : Fin 2) : N ∣ Algebra.norm ℤ (v i) :=
    Ideal.absNorm_dvd_norm_of_mem (b i).property
  have hd : N ∣ cross K (v 0) (v 1) :=
    dvd_sub (dvd_sub (Ideal.absNorm_dvd_norm_of_mem
      (J.val.add_mem (b 0).property (b 1).property)) (dvd 0)) (dvd 1)
  obtain ⟨A,hA⟩ := dvd 0
  obtain ⟨B,hB⟩ := hd
  obtain ⟨C,hC⟩ := dvd 1
  refine ⟨A,B,C,?_,?_,?_⟩
  · have hne : v 0 ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
    have hpos : 0 < Algebra.norm ℤ (v 0) :=
      lt_of_le_of_ne (norm_nonnegative K hK _) (Ne.symm (mt Algebra.norm_eq_zero_iff.mp hne))
    rw [hA] at hpos
    exact pos_of_mul_pos_right hpos hn.le
  · have h := discr_formula K hK v
    rw [hA,hB,hC] at h
    have hh : Algebra.discr ℤ v = N^2 * NumberField.discr K := discr_ideal J b hK
    rw [hh] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hn.ne')
    linear_combination h
  · intro p
    rw [coords_eq,norm_formula K hK]
    change Algebra.norm ℤ (v 0) * _ + cross K (v 0) (v 1) * _ * _ +
      Algebra.norm ℤ (v 1) * _ = N * _
    rw [hA,hB,hC]
    ring

theorem ideal_equiv :
    ∃ A B C : ℤ, 0 < A ∧ B^2 - 4*A*C = NumberField.discr K ∧
    ∀ n : ℕ, 0 < n →
      Nonempty (Reps A B C n ≃ (𝓞 K)ˣ × Ideals (ClassGroup.mk0 J)⁻¹ n) := by
  let e := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hK)
  let b := Ideal.selfBasis e J.val (nonZeroDivisors.coe_ne_zero J)
  obtain ⟨A,B,C,hA,hD,hf⟩ := integral_form J b hK
  refine ⟨A,B,C,hA,hD,fun n hn ↦ ⟨Equiv.trans ?_ (sliceEquiv J n hn).symm⟩⟩
  apply Equiv.subtypeEquiv (coords J b)
  intro v
  change _ ↔ (Ideal.span {(coords J b v).val}).absNorm = n * J.val.absNorm
  rw [Ideal.absNorm_span_singleton]
  have h : 0 ≤ Algebra.norm ℤ (coords J b v).val := norm_nonnegative K hK _
  have hnz : (J.val.absNorm : ℤ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'
  rw [← Int.natCast_inj, Int.natAbs_of_nonneg h, hf, Nat.cast_mul,mul_comm (n : ℤ),
    mul_right_inj' hnz]

omit hK in
theorem binary (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (c : ClassGroup (𝓞 K)) :
    ∃ A B C : ℤ, 0 < A ∧ B^2 - 4*A*C = NumberField.discr K ∧
      ∀ n : ℕ, 0 < n → Finite (Reps A B C n) ∧
        Nat.card (Reps A B C n) = Nat.card (𝓞 K)ˣ * Nat.card (Ideals c n) := by
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective c⁻¹
  obtain ⟨A,B,C,hA,hD,hf⟩ := ideal_equiv J hK
  rw [hJ,inv_inv] at hf
  refine ⟨A,B,C,hA,hD,fun n hn ↦ ?_⟩
  obtain ⟨e⟩ := hf n hn
  have := units_finite K hK
  have := finite_ideals c n
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans (Nat.card_prod _ _)⟩

end
end Level23.Artin.CubicFamily.Lattice
