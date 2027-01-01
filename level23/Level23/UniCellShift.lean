module
public import Level23.UniCellFront

/-! The local Hecke representatives are permuted modulo the local level. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section

local instance instPrimeCellShift (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place} [Spec v]

private theorem stretch_bottom {g : G (localRing v)} (h : condP v g) (hb : bad v) :
    let a := scale (uniformizer v) 1
    ‖(a⁻¹*g*a) 1 0‖ < 1 ∧ ‖(a⁻¹*g*a) 1 1-1‖ < 1 := by
  simp only [scale,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
  simp [uniformizer_val,norm_mul]
  constructor
  · have hh : ‖(prime v : localRing v)‖ < 1 := Padic.norm_p_lt_one
    rw [← Padic.norm_p]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.1 1 0)).trans_lt hh
  exact (h.2 hb).2

theorem stretch {g : G (localRing v)} (hg : g ∈ levelP v) :
    let a := scale (uniformizer v) 1
    a⁻¹ * g * a ∈ levelP v ↔ ‖g 0 1‖ < 1 := by
  let a := scale (uniformizer v) 1
  let k := weylP v * g * weylP v
  have hk : k ∈ Principal.ints v := (Principal.ints v).mul_mem
    ((Principal.ints v).mul_mem (Principal.weyl_ints v) (level_le_ints v hg))
    (Principal.weyl_ints v)
  have he : (Principal.affine v)⁻¹ * k * Principal.affine v = a⁻¹ * g * a := by
    change (weylP v * a)⁻¹ * (weylP v * g * weylP v) * (weylP v * a) = _
    rw [mul_inv_rev, mul_assoc (a⁻¹),← mul_assoc (weylP v)⁻¹, inv_mul_cancel_left,
      ← mul_assoc, mul_assoc a⁻¹, mul_assoc g, weylP_mul_self, mul_one]
  have hi : a⁻¹ * g * a ∈ Principal.ints v ↔ ‖g 0 1‖ < 1 := by
    have aux := Principal.iw_mem v k
    rw [and_iff_right hk,Principal.iw_iff,and_iff_right hk] at aux
    rw [← he,Principal.affine_conj,← aux,show k 1 0 = g 0 1 by unfold k;rw [weylP_right,weylP_left];rfl]
  refine ⟨fun h => hi.mp (level_le_ints v h),fun h => ?_⟩
  have hh := hi.mpr h
  change integralP v (a⁻¹ * g * a) at hh
  rw [levelP_iff]
  refine ⟨⟨hh.1,stretch_bottom ((levelP_iff v _).mp hg).1⟩,hh.2,?_⟩
  rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
  exact stretch_bottom ((levelP_iff v _).mp hg).2

theorem shift_test {k : G (localRing v)} (hk : k ∈ levelP v) (i j : Ixp v) :
    (primeShift v j)⁻¹ * (k * primeShift v i) ∈ levelP v ↔
    ‖((front v j)⁻¹ * (k * front v i)) 0 1‖ < 1 := by
  have hj := (levelP v).inv_mem (front_mem v j)
  have h := (levelP v).mul_mem hj ((levelP v).mul_mem hk (front_mem v i))
  have hh := stretch h
  dsimp only at hh
  rw [← hh,shift_decomp,shift_decomp,mul_inv_rev,mul_inv_rev]
  simp only [mul_assoc]
  rw [Subgroup.mul_mem_cancel_left _ ((levelP v).inv_mem (tail_mem v j))]
  simp only [← mul_assoc]
  rw [Subgroup.mul_mem_cancel_right _ (tail_mem v i)]

theorem shift_inj (i j : Ixp v) (h : (primeShift v j)⁻¹ * primeShift v i ∈ levelP v) :
    i = j := by
  have he := shift_test (levelP v).one_mem i j
  simp only [one_mul] at he
  exact (front_unique v _ _ (he.mp h)).symm

theorem shift_perm (k : G (localRing v)) (hk : k ∈ levelP v) :
    ∃ σ : Equiv.Perm (Ixp v), ∀ i, (primeShift v (σ i))⁻¹ * (k * primeShift v i) ∈ levelP v := by
  have H (i : Ixp v) : ∃ j, (primeShift v j)⁻¹ * (k * primeShift v i) ∈ levelP v := by
    obtain ⟨j,hj⟩ := front_select v _ ((levelP v).mul_mem hk (front_mem v i))
    exact ⟨j,(shift_test hk i j).mpr hj⟩
  choose σ hσ using H
  have hi : Function.Injective σ := by
    intro i j h
    apply shift_inj
    have hh := hσ i
    rw [h] at hh
    convert (levelP v).mul_mem ((levelP v).inv_mem (hσ j)) hh using 1
    group
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi),hσ⟩

end
end Level23.Adelic.Uniform
