module
public import Level23.PlaceWeyl

/-! An integral pivot adapted to the subgroup with lower-left entry divisible by the prime. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable {v : Place}

theorem weylP_left (g : G (localRing v)) (i j : Fin 2) :
    (weylP v * g) i j = g (1-i) j := by
  fin_cases i <;> simp [weylP,Matrix.mul_apply,Fin.sum_univ_two]

theorem weylP_right (g : G (localRing v)) (i j : Fin 2) :
    (g * weylP v) i j = g i (1-j) := by
  fin_cases j <;> simp [weylP,Matrix.mul_apply,Fin.sum_univ_two]

def switchP (v : Place) (i : Bool) : G (localRing v) := if i then weylP v else 1

theorem switchP_self (v : Place) (i : Bool) : switchP v i * switchP v i = 1 := by
  cases i <;> simp [switchP,weylP_mul_self]

theorem switchP_pair (v : Place) (i j : Bool) :
    switchP v i * switchP v j = switchP v (i ^^ j) := by
  cases i <;> cases j <;> simp [switchP,weylP_mul_self]

theorem iwahori_pivot (g : G (localRing v)) :
    ∃ i j : Bool, let m := switchP v i * g * switchP v j
      m 1 1 ≠ 0 ∧
        (if i then ‖m 0 1‖ < ‖m 1 1‖ else ‖m 0 1‖ ≤ ‖m 1 1‖) ∧
        (if j then ‖m 1 0‖ ≤ ‖m 1 1‖ else ‖m 1 0‖ < ‖m 1 1‖) := by
  by_cases hc : ‖g 0 0‖ ≤ ‖g 1 0‖ ∧ ‖g 1 1‖ ≤ ‖g 1 0‖
  · have hn : g 1 0 ≠ 0 := by
      intro hd
      have ha := norm_le_zero_iff.mp (by simpa [hd] using hc.1 : ‖g 0 0‖ ≤ 0)
      apply g.det.ne_zero
      rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,ha,hd]
      ring
    exact ⟨false,true,by simpa [switchP,weylP_right] using And.intro hn hc⟩
  by_cases ha : ‖g 1 0‖ < ‖g 0 0‖ ∧ ‖g 0 1‖ ≤ ‖g 0 0‖
  · have hn : g 0 0 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt ha.1)
    exact ⟨true,true,by simpa [switchP,weylP_right,weylP_left] using And.intro hn ha⟩
  by_cases hd : ‖g 0 1‖ ≤ ‖g 1 1‖ ∧ ‖g 1 0‖ < ‖g 1 1‖
  · have hn : g 1 1 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hd.2)
    exact ⟨false,false,by simpa [switchP] using And.intro hn hd⟩
  have hb : ‖g 1 1‖ < ‖g 0 1‖ ∧ ‖g 0 0‖ < ‖g 0 1‖ := by grind
  have hn : g 0 1 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hb.1)
  exact ⟨true,false,by simpa [switchP,weylP_left] using And.intro hn hb⟩

end
end Level23.Adelic
