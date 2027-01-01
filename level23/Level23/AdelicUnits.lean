module
public import Level23.AdelicApprox
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
open NumberField IsDedekindDomain Topology Filter Rat.HeightOneSpectrum
open scoped MatrixGroups NumberField.AdeleRing
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime := ⟨(primesEquiv v).property⟩

theorem pv_unit (u : Fˣ) (v : Place) : pv v u.val ≠ 0 :=
  (u.isUnit.map (pv v)).ne_zero

theorem pv_inv (u : Fˣ) (v : Place) : pv v (u⁻¹).val = (pv v u.val)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← map_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one])).symm

theorem finite_bad (u : Fˣ) : ∀ᶠ v in cofinite, ‖pv v u.val‖ = 1 := by
  filter_upwards [eventually_int u.val, eventually_int (u⁻¹).val] with v h h'
  rw [pv_inv,norm_inv] at h'
  exact h.antisymm ((inv_le_one₀ (norm_pos_iff.mpr (pv_unit u v))).mp h')

private theorem balance_on (S : Set Place) (hs : S.Finite) (u : Fˣ) :
    ∃ r : ℚ, 0 < r ∧ (∀ v ∈ S, ‖(r : localRing v)‖ * ‖pv v u.val‖ = 1) ∧
      ∀ w ∉ S, ‖(r : localRing w)‖ = 1 := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert v S hv hs ih =>
    obtain ⟨r,hr,h1,h2⟩ := ih
    let x := pv v u.val
    let q := (prime v : ℚ)^(-x.valuation)
    have hq : 0 < q := zpow_pos (by exact_mod_cast (primesEquiv v).property.pos) _
    have ho (w : Place) (hne : w ≠ v) : ‖(q : localRing w)‖ = 1 := by
      rw [show (q : localRing w) = (prime v : localRing w)^(-x.valuation) by
        unfold q; push_cast; rfl, norm_zpow, other_norm hne, one_zpow]
    refine ⟨q*r,mul_pos hq hr,?_,?_⟩
    · intro w hw
      rw [Rat.cast_mul,norm_mul]
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · rw [h2 _ hv,mul_one]
        change ‖(q : localRing _)‖ * ‖x‖ = 1
        unfold q
        rw [Rat.cast_zpow,Rat.cast_natCast,Padic.norm_p_zpow,
          Padic.norm_eq_zpow_neg_valuation (show x ≠ 0 from pv_unit _ _),
          ← zpow_add₀ (by exact_mod_cast (primesEquiv _).property.ne_zero), neg_add_cancel, zpow_zero]
      · rw [ho w (by rintro rfl; contradiction),one_mul,h1 _ hw]
    · intro w hw
      rw [Set.mem_insert_iff,not_or] at hw
      rw [Rat.cast_mul,norm_mul,ho w hw.1,h2 _ hw.2,one_mul]

/-- Every finite idele of ℚ can be scaled by a positive rational into the local units. -/
theorem balance (u : Fˣ) :
    ∃ r : ℚ, 0 < r ∧ ∀ v, ‖pv v (qf r * u.val)‖ = 1 := by
  let S := {v | ‖pv v u.val‖ ≠ 1}
  obtain ⟨r,hr,h1,h2⟩ := balance_on S (finite_bad u) u
  refine ⟨r,hr,fun v => ?_⟩
  rw [map_mul,pv_rat,norm_mul]
  by_cases hv : v ∈ S
  · exact h1 _ hv
  · rw [h2 _ hv, one_mul]
    exact not_not.mp hv

open scoped _root_.Classical in
def selector (a c : F) : F :=
  ⟨fun v => if Valued.v (a v) < Valued.v (c v) then 1 else 0,
    Eventually.of_forall (fun v => by dsimp only; split <;> simp)⟩

theorem pivot_val (a c : F) (v : Place) :
    Valued.v ((a + selector a c * c) v) = max (Valued.v (a v)) (Valued.v (c v)) := by
  change Valued.v (a v + (if Valued.v (a v) < Valued.v (c v) then 1 else 0) * c v) = _
  split
  · rename_i h
    rw [one_mul,max_eq_right h.le]
    exact Valuation.map_add_eq_of_lt_right _ h
  · rename_i h
    rw [zero_mul,add_zero,max_eq_left (le_of_not_gt h)]

theorem pivot_unit (a c b d : F) (h : b * a + d * c = 1) :
    IsUnit (a + selector a c * c) := by
  have he (v : Place) : b v * a v + d v * c v = 1 := congrArg (fun z : F => z v) h
  rw [FiniteAdeleRing.isUnit_iff]
  constructor
  · intro v hz
    have H := pivot_val a c v
    rw [hz,map_zero] at H
    have ha := (Valued.v.zero_iff).mp (le_bot_iff.mp
      ((le_max_left (Valued.v (a v)) (Valued.v (c v))).trans_eq H.symm))
    have hc := (Valued.v.zero_iff).mp (le_bot_iff.mp
      ((le_max_right (Valued.v (a v)) (Valued.v (c v))).trans_eq H.symm))
    simpa [ha,hc] using he v
  · filter_upwards [a.cofinite_mem_adicCompletionIntegers, c.cofinite_mem_adicCompletionIntegers,
      b.cofinite_mem_adicCompletionIntegers, d.cofinite_mem_adicCompletionIntegers] with v ha hc hb hd
    rw [pivot_val]
    refine le_antisymm (max_le ha hc) ?_
    have h := Valued.v.map_add (b v * a v) (d v * c v)
    rw [he,map_one,map_mul,map_mul] at h
    exact h.trans (max_le_max (mul_le_of_le_one_left zero_le hb)
      (mul_le_of_le_one_left zero_le hd))

end
end Level23.Adelic
