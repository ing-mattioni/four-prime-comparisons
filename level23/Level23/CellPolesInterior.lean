module
public import Level23.CellPoles
public import Level23.CellPolesResidue

/-! A cut at the interior integer a+1 turns the two simple endpoint
residues into the leading coefficient of the double pole. -/
@[expose] public section
open NumberField Complex Filter Topology
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split Reciprocity
variable {m : Parameter} (h : System m)

theorem shifts_cut (f : ℂ → ℂ) (a b : ℕ) (s : ℂ) :
    shifts (a+1+b) f s = shifts a f s * shifts b f (s - (a+1)) := by
  simp only [shifts,Nat.add_assoc (a+1)]
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub]

include h in
theorem interior_leading (a b : ℕ) :
    -(outerResidue m a * outerResidue m b) ≠ 0 ∧
    Tendsto (fun s : ℂ => (s-(a+1))^2 * shifts (a+1+b) (splittingCompleted m) s)
      (𝓝[≠] ((a:ℂ)+1)) (𝓝 (-(outerResidue m a * outerResidue m b))) := by
  refine ⟨neg_ne_zero.mpr (mul_ne_zero (outer_nonzero h a) (outer_nonzero h b)),?_⟩
  have ha : Tendsto (fun s : ℂ => s-(a+1)) (𝓝[≠] ((a:ℂ)+1)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto (fun s : ℂ => s-(a+1)) (𝓝 ((a:ℂ)+1))
          (𝓝 (((a:ℂ)+1)-(a+1))) := (continuous_id.sub continuous_const).continuousAt.tendsto
      rw [sub_self] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_ne_zero.mpr hs
  rw [← mul_neg]
  refine ((residue_right h a).mul ((residue_left h b).comp ha)).congr'
    (Filter.Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply,shifts_cut]
  ring

end
end Level23.Cell
