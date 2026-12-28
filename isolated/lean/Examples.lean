import Isolated

/-!
Sharpness of the spectral trichotomy for abstract families. The place type
is ℕ and each trace is constant. These examples make no automorphy claim.
-/
open Isolated Isolated.Parameter Filter
noncomputable section

def traces (x : ℝ) : ℕ → ℝ := fun _ => x

example : D (traces 2) (traces 2) = full := by
  rw [full_iff]
  exact Eventually.of_forall fun _ _ => Or.inr (Or.inr (by norm_num [traces]))

example : D (traces (Real.sqrt 3)) (traces (Real.sqrt 3)) = ∅ := by
  rw [empty_iff]
  norm_num [ordinary,traces,Real.sq_sqrt]
  exact Set.infinite_univ

example : ∃ U : ∀ a, Pair (traces (Real.sqrt 2) a),
    spectralDegrees U U (fun _ => 1) = E := by
  obtain ⟨p⟩ := exists_pair (Real.sqrt 2)
  refine ⟨fun _ => p, ?_⟩
  rw [spectral_eq _ _ _ (Eventually.of_forall fun _ => one_ne_zero),
      degrees_eq _ _ (Eventually.of_forall fun _ => Or.inl rfl), middle_iff]
  constructor
  · exact Eventually.of_forall fun _ _ => Or.inr (Real.sq_sqrt (by norm_num))
  · norm_num [traces, Real.sq_sqrt]
    exact Set.infinite_univ

example {V : Type*} {x z : V → ℝ} (h : D x z = E) :
    mixed x z 1 9 ∧ ¬mixed x z 2 8 := by
  rw [middle_mixed _ _ h 1 9 (by decide) (by decide) (by decide),
      middle_mixed _ _ h 2 8 (by decide) (by decide) (by decide)]
  decide

example {V : Type*} {x z : V → ℝ} {A B : Set ℕ} (h : aligned x z)
    (hx : Bridge.Inputs x z A) (hz : Bridge.Inputs z x B) (h11 : 11 ∈ A) :
    A = full ∧ B = full :=
  Bridge.isolated_lift h hx hz h11 (by simp [E])

/- Exact thresholds, including the first degree in the new progression. -/
example : threshold 4 = 0 ∧ threshold 10 = 1 ∧ threshold 11 = 2 ∧
    threshold 16 = 2 ∧ threshold 17 = 1 ∧ threshold 18 = 2 := by decide

example (j : ℕ) {b : ℂ} (hb : b ≠ 0) : sufficesAt b (12*j+5) 1 :=
  (one_coefficient_iff hb _).mpr (Or.inr (by omega))

example : ¬ sufficesAt 1 258 1 ∧ sufficesAt 1 258 2 := by
  rw [optimal_prefix one_ne_zero, optimal_prefix one_ne_zero]
  decide

example (m : ℕ) (hm : 11 ≤ m) (he : m%12 ≠ 5) :
    ∃ (x : ℝ) (u : Pair x), ‖u.a‖ = 1 ∧ ‖u.b‖ = 1 ∧
      (Euler.poly (scale 1 (sym u m))).coeff 1 =
        (Euler.poly (scale 1 (row u u (Fusion.v m)))).coeff 1 ∧
      (Euler.poly (scale 1 (sym u m))).coeff 2 ≠
        (Euler.poly (scale 1 (row u u (Fusion.v m)))).coeff 2 := by
  obtain ⟨x,u,_,_,_,ha,hb,h⟩ := tempered_witness m hm he
  exact ⟨x,u,ha,hb,(h 1 one_ne_zero).1,(h 1 one_ne_zero).2.1⟩

example {V : Type*} {x z : V → ℝ} (ha : aligned x z) (h : linearMatch x z 17) :
    ∀ᶠ u in cofinite, ∀ n : ℕ,
      agrees (Fusion.v n) n (x u) (z u) ∧ agrees (Fusion.v n) n (z u) (x u) :=
  linear_all ha (by decide) h
