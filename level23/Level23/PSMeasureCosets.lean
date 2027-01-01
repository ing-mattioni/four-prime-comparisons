module
public import Level23.PSMeasureI

/-! The p+1 disjoint right-Iwahori classes of GL₂(ℤₚ). -/
@[expose] public section
open NumberField MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Classical ENNReal ComplexConjugate
namespace Level23.Adelic.Principal
open Orbit
noncomputable section

local instance instPrimePSMeasureI (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩


variable (v : Place)
abbrev Residue := Fin (prime v)
abbrev Labels := Option (Residue v)

def rep : Labels v → G (localRing v)
  | none => 1
  | some i => upper (i.val : localRing v) * weylP v

theorem weyl_ints : weylP v ∈ ints v := by
  change integralP _ _
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [weylP]

theorem rep_mem (i : Labels v) : rep v i ∈ ints v := by
  cases i with
  | none => exact (ints v).one_mem
  | some i =>
    have h : ‖(i.val : localRing v)‖ ≤ 1 := by
      simpa using (Padic.norm_int_le_one (p := prime v) (i.val : ℤ))
    exact (ints v).mul_mem (level_le_ints v (upper_levelP _ h)) (weyl_ints v)

def cell (i : Labels v) : Set (G (localRing v)) :=
  ((rep v i)⁻¹ * ·) ⁻¹' (iw v : Set (G (localRing v)))

theorem cell_open (i : Labels v) : IsOpen (cell v i) :=
  (iw_open v).preimage (continuous_const.mul continuous_id)

theorem cell_compact (i : Labels v) : IsCompact (cell v i) :=
  (Homeomorph.mulLeft (rep v i)⁻¹).isCompact_preimage.mpr (iw_compact v)

theorem rep_entry (i : Residue v) (k : G (localRing v)) :
    ((rep v (some i))⁻¹ * k) 1 0 = k 0 0 - (i.val : localRing v) * k 1 0 := by
  simp [rep,weylP,upper,Matrix.mul_apply,Fin.sum_univ_two,
    sub_eq_add_neg]

theorem residue (x : localRing v) (hx : ‖x‖ ≤ 1) :
    ∃! i : Residue v, ‖x - (i.val : localRing v)‖ < 1 := by
  let z : ℤ_[prime v] := ⟨x,hx⟩
  refine ⟨⟨z.zmodRepr,z.zmodRepr_lt_p⟩,?_,?_⟩
  · have h := PadicInt.norm_sub_zmodRepr_lt_one z
    rwa [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast] at h
  · intro j hj
    apply Fin.ext
    symm
    apply PadicInt.zmodRepr_unique _ _ j.isLt
    rwa [IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits,PadicInt.norm_def,
      PadicInt.coe_sub,PadicInt.coe_natCast]

theorem cells_cover : (ints v : Set (G (localRing v))) = ⋃ i, cell v i := by
  ext k
  rw [Set.mem_iUnion]
  constructor
  · intro hk
    by_cases h : ‖k 1 0‖ < 1
    · refine ⟨none,?_⟩
      change ((1 : G (localRing v))⁻¹ * k) ∈ iw v
      rw [inv_one,one_mul,iw_iff]
      exact ⟨hk,h⟩
    have hu : ‖k 1 0‖ = 1 := le_antisymm ((show integralP v k from hk).1 _ _) (not_lt.mp h)
    have hz : k 1 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
    have hb : ‖k 0 0 / k 1 0‖ ≤ 1 := by
      rw [norm_div,hu,div_one]; exact (show integralP v k from hk).1 _ _
    obtain ⟨i,hi,_⟩ := residue v _ hb
    refine ⟨some i,(iw_iff v _).mpr ⟨(ints v).mul_mem ((ints v).inv_mem (rep_mem v _)) hk,?_⟩⟩
    rw [rep_entry,show k 0 0 - (i.val : localRing v) * k 1 0 =
      (k 0 0 / k 1 0 - (i.val : localRing v)) * k 1 0 by rw [sub_mul,div_mul_cancel₀ _ hz],
      norm_mul,hu,mul_one]
    exact hi
  · rintro ⟨i,hi⟩
    have h := (ints v).mul_mem (rep_mem v i) ((iw_iff v _).mp hi).1
    rwa [mul_inv_cancel_left] at h

theorem rep_unique (i j : Labels v) (h : (rep v i)⁻¹ * rep v j ∈ iw v) : i = j := by
  have hh := ((iw_iff v _).mp h).2
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => simp [rep,weylP,upper,Matrix.mul_apply,Fin.sum_univ_two] at hh
  | some i =>
    rw [rep_entry] at hh
    cases j with
    | none => simp [rep] at hh
    | some j =>
      have hb : ‖(j.val : localRing v)‖ ≤ 1 := by
        simpa using (Padic.norm_int_le_one (p := prime v) (j.val : ℤ))
      apply congrArg some
      apply (residue v _ hb).unique
      · simpa [rep,weylP,upper,Matrix.mul_apply,Fin.sum_univ_two] using hh
      · simp

theorem cell_disjoint : Pairwise (fun i j => Disjoint (cell v i) (cell v j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun k hi hj => hij (rep_unique v _ _ ?_)
  change (rep v i)⁻¹ * k ∈ iw v at hi
  change (rep v j)⁻¹ * k ∈ iw v at hj
  convert (iw v).mul_mem hi ((iw v).inv_mem hj) using 1
  group

end
end Level23.Adelic.Principal
