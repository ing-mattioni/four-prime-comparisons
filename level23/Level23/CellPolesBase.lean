module
public import Level23.CellProduct
public import Level23.SplZetaClass
public import Level23.SplSignBoundary

/-! Exact polar orders for the completed sextic zeta function. The
nonvanishing required at positive integers follows directly from the
ideal series by taking real parts and retaining the unit ideal. -/
@[expose] public section
open NumberField Complex Filter Topology
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split Reciprocity
variable {m : Parameter} (h : System m)

include h

theorem completed_continuous {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    ContinuousAt (splittingCompleted m) s :=
  ((differentiableAt_completedZeta h0 h1).continuousAt.mul
    ((sign_entire m).2 s).continuousAt).mul (((h.analytic.complete_holo s).continuousAt).pow 2)

theorem ideal_series_positive (n : ℕ) (hn : 1 < n) :
    0 < (splittingZeta m n).re := by
  have hs : 1 < (n : ℂ).re := by simpa using hn
  have ht := Complex.hasSum_re (splitting_series h hs)
  rw [← ht.tsum_eq]
  refine ht.summable.tsum_pos ?_ 1 ?_
  · intro j
    by_cases hj : j = 0
    · simp [hj,LSeries.term]
    rw [LSeries.term_of_ne_zero hj,cpow_natCast]
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_pow,
      ← Complex.ofReal_div,Complex.ofReal_re]
    positivity
  · simp [LSeries.term,Ideal.absNorm_eq_one_iff]

theorem completed_pos_integer (n : ℕ) (hn : 1 < n) : splittingCompleted m n ≠ 0 := by
  have hs : 1 < (n : ℂ).re := by simpa using hn
  have hN : (↑(Real.sqrt (level m)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast level_pos m)).ne'
  rw [splitting_completion h hs,splitting_scale,← Gammaℝ_mul_Gammaℝ_add_one]
  refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (cpow_ne_zero_iff.mpr (.inl hN))
    (mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by linarith)) (Gammaℝ_ne_zero_of_re_pos ?_)))) ?_
  · rw [add_re,one_re]; linarith
  intro hz
  have hh := ideal_series_positive h n hn
  rw [hz,zero_re] at hh
  exact lt_irrefl _ hh

theorem completed_order_one :
    meromorphicOrderAt (splittingCompleted m) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  have hn : complete m (disc m) (level m) 1 ≠ 0 := by
    intro he
    have hh := h.cubicZeta.nonvanishing
    rw [complete] at he
    rw [ordinary,(mul_eq_zero.mp he).resolve_left (by norm_num),zero_mul,zero_mul] at hh
    exact hh rfl
  have ht := (completedRiemannZeta_residue_one.mul
    ((sign_entire m).2.continuous.tendsto 1 |>.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ)))).mul
    (((h.analytic.complete_holo.continuous.tendsto 1).mono_left nhdsWithin_le_nhds).pow 2)
  have he : meromorphicOrderAt (fun s : ℂ => (s-1) * splittingCompleted m s) 1 = 0 := by
    apply (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero
      (MeromorphicAt.mul (f := fun s : ℂ => s-1) (by fun_prop) ((splitting_continues h).completed 1))).mp
    refine ⟨_,mul_ne_zero (mul_ne_zero one_ne_zero (sign_nonzero_right m (s := 1) (by simp)))
      (pow_ne_zero 2 hn),?_⟩
    refine ht.congr' (Filter.Eventually.of_forall fun s => ?_)
    simp only [splittingCompleted,mul_assoc,Pi.mul_apply]
  rw [fun_meromorphicOrderAt_mul (f := fun s : ℂ => s-1) (by fun_prop)
    ((splitting_continues h).completed 1),meromorphicOrderAt_id_sub_const] at he
  cases ho : meromorphicOrderAt (splittingCompleted m) 1 with
  | top => simp [ho] at he
  | coe z =>
    rw [ho,← WithTop.coe_one,← WithTop.coe_add,← WithTop.coe_zero,WithTop.coe_inj] at he
    exact congrArg WithTop.some (by omega)

theorem completed_order_reflect (s : ℂ) :
    meromorphicOrderAt (splittingCompleted m) s = meromorphicOrderAt (splittingCompleted m) (1-s) := by
  have he : splittingCompleted m ∘ (fun z : ℂ => 1-z) = splittingCompleted m :=
    funext (splitting_reflection h)
  simpa only [he] using meromorphicOrderAt_comp_of_deriv_ne_zero
    (f := splittingCompleted m) (g := fun z : ℂ => 1-z) (x := s) (by fun_prop) (by simp)

end
end Level23.Cell
