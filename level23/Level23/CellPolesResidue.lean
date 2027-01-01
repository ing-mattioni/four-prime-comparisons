module
public import Level23.CellPolesBase
public import Level23.SplSignEndpoint

/-! Class-number normalizations of the two outer residues. -/
@[expose] public section
open NumberField NumberField.Units Complex Filter Topology
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split Reciprocity
variable {m : Parameter} (h : System m)

def outerResidue (m : Parameter) (r : ℕ) : ℂ :=
  4 * (↑(regulator (L m)) : ℂ) * classNumber (L m) *
    ∏ j ∈ Finset.range r, splittingCompleted m (↑(r:ℕ) + 1 - j)

include h

theorem plane_value_one :
    complete m (disc m) (level m) 1 =
      2 * (↑(regulator (Geom.F m)) : ℂ) * classNumber (Geom.F m) := by
  have hn : (↑(width (level m)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (width_pos (by exact_mod_cast level_pos m)).ne'
  have he : complete m (disc m) (level m) 1 =
      2 * ordinary m (disc m) (level m) 1 * ↑(width (level m)) := by
    rw [complete,ordinary,cpow_one,Gamma_one,inv_one,mul_one]
    field_simp
  have hN : (↑(Real.sqrt (level m)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast level_pos m)).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [he,h.cubicZeta.class_number_formula,width]
  push_cast
  field_simp

theorem completed_residue :
    Tendsto (fun s : ℂ => (s-1) * splittingCompleted m s) (𝓝[≠] 1)
      (𝓝 (4 * (↑(regulator (L m)) : ℂ) * classNumber (L m))) := by
  have ht := (completedRiemannZeta_residue_one.mul
    ((sign_entire m).2.continuous.tendsto 1 |>.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ)))).mul
    (((h.analytic.complete_holo.continuous.tendsto 1).mono_left nhdsWithin_le_nhds).pow 2)
  have he : 4 * (↑(regulator (L m)) : ℂ) * classNumber (L m) =
      1 * signCompleted m 1 * complete m (disc m) (level m) 1 ^ 2 := by
    rw [(quadratic_endpoints m).2.2,plane_value_one h]
    have hc := congrArg Complex.ofReal (class_number_relation h)
    push_cast at hc
    rw [mul_assoc, hc]
    ring
  rw [he]
  refine ht.congr' (Filter.Eventually.of_forall fun s => ?_)
  simp only [splittingCompleted,mul_assoc]

theorem outer_nonzero (r : ℕ) : outerResidue m r ≠ 0 := by
  apply mul_ne_zero
  · have hc : (classNumber (L m) : ℂ) ≠ 0 := by exact_mod_cast (classNumber_pos (L m)).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (regulator_pos _).ne')) hc
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [Finset.mem_range] at hj
  rw [show (r : ℂ) + 1 - j = ((r+1-j : ℕ) : ℂ) by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]]
  exact completed_pos_integer h _ (by omega)

theorem residue_right (r : ℕ) :
    Tendsto (fun s : ℂ => (s - (r+1)) * shifts r (splittingCompleted m) s)
      (𝓝[≠] ((r : ℂ)+1)) (𝓝 (outerResidue m r)) := by
  have ha : Tendsto (fun s : ℂ => s - r) (𝓝[≠] ((r : ℂ)+1)) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto (fun s : ℂ => s - r) (𝓝 ((r:ℂ)+1)) (𝓝 ((r:ℂ)+1-r)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      rw [add_sub_cancel_left] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun e => hs ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _))
  have hb (j : ℕ) (hj : j ∈ Finset.range r) :
      Tendsto (fun s : ℂ => splittingCompleted m (s-j)) (𝓝[≠] ((r:ℂ)+1))
        (𝓝 (splittingCompleted m ((r:ℂ)+1-j))) := by
    have hj' : (j : ℝ) < r := by exact_mod_cast Finset.mem_range.mp hj
    have hgt : 1 < ((r:ℂ)+1-j).re := by simp; linarith
    have h0 : (r:ℂ)+1-j ≠ 0 := by intro e; rw [e,zero_re] at hgt; linarith
    have h1 : (r:ℂ)+1-j ≠ 1 := by intro e; rw [e,one_re] at hgt; linarith
    exact (completed_continuous h h0 h1).tendsto.comp
      ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine (((completed_residue h).comp ha).mul (tendsto_finsetProd (Finset.range r) hb)).congr'
    (Filter.Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply,shifts,Finset.prod_range_succ,← sub_add_eq_sub_sub]
  ring

theorem residue_left (r : ℕ) :
    Tendsto (fun s : ℂ => s * shifts r (splittingCompleted m) s)
      (𝓝[≠] 0) (𝓝 (-outerResidue m r)) := by
  have ha : Tendsto (fun s : ℂ => r+1-s) (𝓝[≠] 0) (𝓝[≠] ((r:ℂ)+1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto (fun s : ℂ => r+1-s) (𝓝 0) (𝓝 ((r:ℂ)+1-0)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      rw [sub_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun e => hs (sub_eq_self.mp e)
  refine ((residue_right h r).comp ha).neg.congr' (Filter.Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply,reflection (splitting_reflection h)]
  ring

end
end Level23.Cell
