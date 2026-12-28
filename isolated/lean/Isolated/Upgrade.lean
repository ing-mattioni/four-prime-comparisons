import Isolated.Optimal

/-!
# From one linear coefficient in one degree to all degrees

The cofinite conclusion has a single exceptional set for every degree in
both orientations. Extraction is needed for an arbitrary proposed family.
-/
noncomputable section
namespace Isolated
open Filter Euler

/-- Exact degrees where a single diagonal trace match forces ordinary order. -/
theorem first_forces_ordinary_iff (m : ℕ) :
    (∀ x : ℝ, hit x m → ordinary x) ↔ (5 ≤ m ∧ m ≤ 7) ∨ m%12 = 5 := by
  constructor
  · intro h
    have hc := (single_iff m).mp (fun x hx => Or.inr (Or.inl (h x hx)))
    have hn : ¬ allowed m := by
      intro ha
      have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      have hi := all_powers (x := Real.sqrt 2) (m := m) (Or.inr (Or.inr ⟨hs,ha⟩)) 1
      rw [c_one] at hi
      have hh := h _ hi
      norm_num [ordinary,hs] at hh
    unfold allowed at hn
    omega
  · intro he x hx
    have ha := (single_iff m).mpr (by omega) x hx
    rcases ha with hl|ho|⟨_,hl⟩
    · omega
    · exact ho
    · unfold allowed at hl
      omega

variable {V : Type*} {x z : V → ℝ} {m : ℕ}

/-- Agreement at the first power for the explicit candidate only. -/
def linearMatch (x z : V → ℝ) (m : ℕ) : Prop :=
  ∀ᶠ u in cofinite, p (x u) m = Fusion.eval (Fusion.v m) (x u) (z u)

theorem linear_regular (hd : (5 ≤ m ∧ m ≤ 7) ∨ m%12 = 5)
    (h : linearMatch x z m) : Regular x z := by
  filter_upwards [h] with u hu he
  apply (first_forces_ordinary_iff m).mpr hd
  rw [← he,on_diagonal] at hu
  exact hu

/-- All degrees, both orientations, with a common finite exceptional set. -/
theorem linear_all (ha : aligned x z) (hd : (5 ≤ m ∧ m ≤ 7) ∨ m%12 = 5)
    (h : linearMatch x z m) :
    ∀ᶠ u in cofinite, ∀ n : ℕ,
      agrees (Fusion.v n) n (x u) (z u) ∧ agrees (Fusion.v n) n (z u) (x u) := by
  filter_upwards [ha,aligned_swap x z ha,linear_regular hd h] with u hu hu' hr n
  rw [candidate_local hu,candidate_local hu']
  exact ⟨fun he => Or.inr (Or.inl (hr he)),
    fun he => Or.inr (Or.inl (he.symm ▸ hr he.symm))⟩

namespace Certificate
open Orthogonal

variable {b : V → ℂ} {l r : V → List ℂ} {k e : ℕ}

/-- Conditional first-coefficient upgrade for a family that admits extraction. -/
theorem linear_candidate (he : e ≤ 1) (hb : ∀ᶠ u in cofinite, b u ≠ 0)
    (hl : ∀ᶠ u in cofinite, represents (l u) (b u) (fun j => p (c (x u) j) (2*k+e)))
    (hex : extraction x z b l r k e)
    (h : ∀ᶠ u in cofinite, (poly (l u)).coeff 1 = (poly (r u)).coeff 1) :
    linearMatch x z (2*k+e) := by
  have ht : ∀ᶠ u in cofinite, tr (l u) 1 = tr (r u) 1 := by
    filter_upwards [h] with u hu
    exact (prefix_iff _ _ 1).mp (fun i hi => by
      interval_cases i
      · simp
      · exact hu) 1 le_rfl le_rfl
  obtain ⟨w,⟨a⟩,hs⟩ := hex ht
  have hr := hs (saturation he a)
  simp only [identify_row he a, expand_coeff] at hr
  filter_upwards [ht,hl,hr,hb] with u hu hlu hru hbu
  rw [hlu 1 le_rfl,hru 1 le_rfl, pow_one,mul_right_inj' hbu,Complex.ofReal_inj] at hu
  simpa using hu

/-- If the candidate is available as a lift whenever the characters agree
cofinitely, the first coefficient in one indicated degree forces every
higher lift in both orientations. -/
theorem linear_lifts {A B : Set ℕ}
    (he : e ≤ 1) (ha : aligned x z) (hb : ∀ᶠ u in cofinite, b u ≠ 0)
    (hl : ∀ᶠ u in cofinite, represents (l u) (b u) (fun j => p (c (x u) j) (2*k+e)))
    (hex : extraction x z b l r k e)
    (h : ∀ᶠ u in cofinite, (poly (l u)).coeff 1 = (poly (r u)).coeff 1)
    (hd : (5 ≤ 2*k+e ∧ 2*k+e ≤ 7) ∨ (2*k+e)%12 = 5)
    (hx : degrees x z ⊆ A) (hz : degrees z x ⊆ B) :
    full ⊆ A ∧ full ⊆ B := by
  have hr := linear_regular hd (linear_candidate he hb hl hex h)
  rw [degrees_eq x z ha, (full_iff x z).mpr hr] at hx
  rw [degrees_eq z x (aligned_swap x z ha), ← exchange x z, (full_iff x z).mpr hr] at hz
  exact ⟨hx,hz⟩

end Certificate
end Isolated
