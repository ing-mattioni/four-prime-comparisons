import Isolated.Places
import Isolated.Fusion

/-!
# Candidate on both traces

An explicit nonnegative integral vector, rather than a free interpolating
function, supplies the comparison at every power. The off-diagonal power
calculation uses C₃ and C₅ to avoid a choice of primitive root.
-/
noncomputable section
namespace Isolated
open Filter Fusion

def paired (a b : ℝ) : Prop := a*b = -1 ∧ a^2+b^2 = 3

theorem paired_powers {a b : ℝ} (h : paired a b) (r : ℤ) :
    (c a r = c b r ∧ ordinary (c a r)) ∨ paired (c a r) (c b r) := by
  obtain ⟨hp,hs⟩ := h
  have h3 : b = c a 3 := by
    rw [c_three]
    linear_combination b*hp - a*hs
  have h5 (y : ℝ) :
      (c y 5)^2 - 4 = (y^2-4)*(y^4-3*y^2+1)^2 := by rw [c_five]; ring
  have hq : a^4-3*a^2+1 = 0 := by
    linear_combination a^2 * hs - (a*b-1)*hp
  have hf : (c a 5)^2 = 4 := by
    apply sub_eq_zero.mp
    rw [h5,hq]; ring
  have hr := central_pow hf r
  rw [c_comp] at hr
  have hd := h5 (c a r)
  rw [hr, sub_self, eq_comm, mul_eq_zero, sub_eq_zero, sq_eq_zero_iff] at hd
  rw [h3, c_comp a 3 r, c_three]
  generalize c a r = y at *
  rcases hd with hd|hd
  · left
    exact ⟨by linear_combination -y*hd, Or.inr (Or.inr hd)⟩
  · right
    constructor
    · linear_combination hd
    · linear_combination (y^2-3)*hd

theorem on_diagonal (m : ℕ) (x : ℝ) : eval (v m) x x = cand x m :=
  Fusion.diagonal m x

/-- All-power comparison with the nine explicit constituents. -/
def agrees (w : Vec) (m : ℕ) (a b : ℝ) :=
  ∀ r : ℤ, 1 ≤ r → p (c a r) m = eval w (c a r) (c b r)

theorem candidate_local {a b : ℝ} (hab : a = b ∨ paired a b) (m : ℕ) :
    agrees (v m) m a b ↔ (a = b → admits a m) := by
  constructor
  · intro hm he
    subst b
    apply (diagonal_iff a m).mp
    have pos (r : ℤ) (hr : 1 ≤ r) : hit (c a r) m := by
      unfold hit
      rw [← on_diagonal, hm r hr]
    intro r
    rcases lt_trichotomy r 0 with h|rfl|h
    · simpa only [c_neg] using pos (-r) (by omega)
    · rw [c_zero]; exact hit_two _
    · exact pos r h
  · intro h r _
    rcases hab with rfl|hp
    · rw [on_diagonal]
      exact all_powers (h rfl) r
    · exact (table m _ _ (paired_powers hp r)).symm

variable {V : Type*} (x z : V → ℝ)

def aligned := ∀ᶠ u in cofinite, x u = z u ∨ paired (x u) (z u)

def degrees : Set ℕ :=
  {m | 5 ≤ m ∧ ∀ᶠ u in cofinite, agrees (v m) m (x u) (z u)}

theorem aligned_swap (ha : aligned x z) : aligned z x := by
  filter_upwards [ha] with u hu
  rcases hu with hu|⟨hp,hs⟩
  · exact Or.inl hu.symm
  · exact Or.inr ⟨by rwa [mul_comm],by rwa [add_comm]⟩

theorem degrees_eq (ha : aligned x z) : degrees x z = D x z := by
  ext m
  apply and_congr_right
  intro _
  apply eventually_congr
  filter_upwards [ha] with u hu
  rw [candidate_local hu, diagonal_iff]

theorem candidate_trichotomy (ha : aligned x z) :
    degrees x z = degrees z x ∧
    (degrees x z = ∅ ∨ degrees x z = E ∨ degrees x z = full) := by
  rw [degrees_eq x z ha, degrees_eq z x (aligned_swap x z ha)]
  exact trichotomy x z

end Isolated
