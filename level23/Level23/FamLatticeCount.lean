module
public import Level23.FamLatticeEmbedding

/-! Generators in a fixed ideal, counted with their unit multiplicity.
The equivalence itself does not require the number field to be quadratic. -/
@[expose] public section
open NumberField
open scoped nonZeroDivisors
namespace Level23.Artin.CubicFamily.Lattice
noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable (J : (Ideal (𝓞 K))⁰) (n : ℕ)

abbrev Ideals (c : ClassGroup (𝓞 K)) (n : ℕ) :=
  {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.val = n ∧ ClassGroup.mk0 I = c}

theorem finite_ideals (c : ClassGroup (𝓞 K)) (n : ℕ) : Finite (Ideals c n) :=
  (Ideal.finite_setOfPred_absNorm_le₀ n).subset (fun _ h ↦ h.1.le)

abbrev Slice := {x : J.val // (Ideal.span {x.val}).absNorm = n * J.val.absNorm}


theorem principal (I : (Ideals (ClassGroup.mk0 J)⁻¹ n)) :
    ∃ x ≠ (0 : 𝓞 K), I.val.val * J.val = Ideal.span {x} :=
  ClassGroup.mk0_eq_mk0_inv_iff.mp I.property.2

def gen (I : (Ideals (ClassGroup.mk0 J)⁻¹ n)) := (principal J n I).choose

theorem gen_spec (I : (Ideals (ClassGroup.mk0 J)⁻¹ n)) :
    gen J n I ≠ 0 ∧ I.val.val * J.val = Ideal.span {gen J n I} :=
  (principal J n I).choose_spec

theorem span_gen (u : (𝓞 K)ˣ) (I : (Ideals (ClassGroup.mk0 J)⁻¹ n)) :
    Ideal.span {gen J n I * (u : 𝓞 K)} = I.val.val * J.val := by
  rw [Ideal.span_singleton_mul_right_unit u.isUnit, ← (gen_spec J n I).2]

def toSlice (p : (𝓞 K)ˣ × (Ideals (ClassGroup.mk0 J)⁻¹ n)) : Slice J n :=
  ⟨⟨gen J n p.2 * (p.1 : 𝓞 K), by
    apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [span_gen]
    exact Ideal.mul_le_right⟩, by
    change (Ideal.span {gen J n p.2 * (p.1 : 𝓞 K)}).absNorm = _
    rw [span_gen,map_mul,p.2.property.1]⟩

theorem toSlice_injective : Function.Injective (toSlice J n) := by
  rintro ⟨u,I⟩ ⟨v,B⟩ he
  have h : gen J n I * (u : 𝓞 K) = gen J n B * (v : 𝓞 K) :=
    congrArg (fun x : Slice J n ↦ x.val.val) he
  have ht := congrArg (fun x : 𝓞 K ↦ Ideal.span {x}) h
  change Ideal.span {gen J n I * (u : 𝓞 K)} = Ideal.span {gen J n B * (v : 𝓞 K)} at ht
  rw [span_gen,span_gen] at ht
  have hIB : I = B := Subtype.ext (Subtype.ext (mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero J) ht))
  subst B
  exact Prod.ext (Units.ext (mul_left_cancel₀ (gen_spec J n I).1 h)) rfl

theorem toSlice_surjective (hn : 0 < n) : Function.Surjective (toSlice J n) := by
  rintro ⟨⟨x,hx⟩,hN⟩
  change (Ideal.span {x}).absNorm = n * J.val.absNorm at hN
  have hJ := Ideal.absNorm_pos_of_nonZeroDivisors J
  have hx0 : x ≠ 0 := by
    intro he
    have := (Nat.mul_pos hn hJ).ne
    rw [he,Ideal.span_singleton_zero,Ideal.absNorm_bot] at hN
    exact this hN
  obtain ⟨B,hB⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  rw [mul_comm] at hB
  have hbn : B.absNorm = n := by
    rw [hB,map_mul] at hN
    exact Nat.eq_of_mul_eq_mul_right hJ hN
  let I : (Ideal (𝓞 K))⁰ := ⟨B, Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp (hbn ▸ hn)⟩
  let Y : (Ideals (ClassGroup.mk0 J)⁻¹ n) := ⟨I,hbn,ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨x,hx0,hB.symm⟩⟩
  have hy : Ideal.span {gen J n Y} = Ideal.span {x} := (gen_spec J n Y).2.symm.trans hB.symm
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hy
  exact ⟨⟨u,Y⟩, Subtype.ext (Subtype.ext hu)⟩

/-- A norm-n ideal in the inverse class contributes exactly one orbit of generators. -/
def sliceEquiv (hn : 0 < n) : ((𝓞 K)ˣ × (Ideals (ClassGroup.mk0 J)⁻¹ n)) ≃ Slice J n :=
  Equiv.ofBijective (toSlice J n) ⟨toSlice_injective J n,toSlice_surjective J n hn⟩

end
end Level23.Artin.CubicFamily.Lattice
