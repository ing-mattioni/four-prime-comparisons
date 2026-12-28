import Isolated.Power

/-!
# A uniform five-power test for positive sums on the diagonal

At normalized trace x, view paired eigenvalues as points y = u + u⁻¹.
Testing against y ↦ c y r gives their power trace. The candidate only uses
2, c x 2, c x 4 or x, c x 3 according to parity. We construct a test that
is zero on this support and nonnegative on every true point. For even
parity a simple zero at 2 suffices by c_even, without assuming temperedness.
-/
noncomputable section
namespace Isolated

abbrev TestMap := (ℝ → ℝ) →ₗ[ℝ] ℝ

private def point (x : ℝ) : TestMap where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem point_apply (x : ℝ) (f : ℝ → ℝ) : point x f = f x := rfl

/-- Symmetric-power measure on inverse pairs. The unpaired central weight
contributes half the mass since c 2 r = 2. -/
def spectrum (x : ℝ) : ℕ → TestMap
  | 0 => (1/2 : ℝ) • point 2
  | 1 => point x
  | n+2 => spectrum x n + point (c x (↑n+2))

def proposal (x : ℝ) (m : ℕ) : TestMap :=
  if m%2 = 0 then
    (p 0 m / 4) • (point (c x 4) - point (c x 2)) +
    (p 1 m / 3) • (point 2 - point (c x 4)) +
    (((m:ℝ)+1) / 12) • (point (c x 4) + (3:ℝ) • point (c x 2) + (2:ℝ) • point 2)
  else
    (p 1 m / 3) • (point x - point (c x 3)) +
    (((m:ℝ)+1) / 6) • (point (c x 3) + (2:ℝ) • point x)

def power (r : ℤ) (y : ℝ) : ℝ := c y r

theorem spectrum_power (x : ℝ) (m : ℕ) (r : ℤ) :
    spectrum x m (power r) = p (c x r) m := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [spectrum, power, p]
  | one => simp [spectrum, power, p]
  | more m ih _ =>
    rw [spectrum, LinearMap.add_apply, point_apply, ih, p_step]
    unfold power; rw [c_comp x (↑m+2) r]

theorem proposal_power (x : ℝ) (m : ℕ) (r : ℤ) :
    proposal x m (power r) = cand (c x r) m := by
  rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with he|he <;>
    simp [proposal, cand, interp, he, power, c_comp x 4 r, c_comp x 2 r,
      c_comp x 3 r] <;> simp only [c_two, c_three, c_four] <;> ring

private def silent (L : TestMap) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ r : ℤ, - (n:ℤ) ≤ r → r ≤ n → L (fun y => f y * c y r) = 0

private theorem shift {L : TestMap} {n : ℕ} {f : ℝ → ℝ}
    (h : silent L (n+1) f) (a : ℝ) : silent L n (fun y => (y-a)*f y) := by
  intro r hr hr'
  have eq : (fun y => (y-a)*f y*c y r) =
      (fun y => f y*c y (r+1)) + (fun y => f y*c y (r-1)) -
      a • (fun y => f y*c y r) := by
    funext y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c_step y r]
    ring
  rw [eq, map_sub, map_add, map_smul, h (r+1) (by omega) (by omega),
    h (r-1) (by omega) (by omega), h r (by omega) (by omega)]
  simp

private theorem lastMoment {L : TestMap} {n : ℕ} {f : ℝ → ℝ} (h : silent L n f) :
    L f = 0 := by
  have hh := h 0 (by omega) (by omega)
  rw [show (fun y => f y*c y 0) = (2:ℝ) • f by
    funext y; simp [mul_comm], map_smul, smul_eq_mul] at hh
  linarith

def probe (x : ℝ) (e : ℕ) (y : ℝ) : ℝ :=
  if e = 0 then
    (x^2-4)*(y-2)*(y-c x 2)^2*(y-c x 4)^2
  else (y-x)^2*(y-c x 3)^2

def bound (e : ℕ) : ℕ := if e = 0 then 5 else 4

theorem test_zero (x : ℝ) (e : ℕ) (L : TestMap)
    (h : ∀ r : ℤ, -(bound e : ℤ) ≤ r → r ≤ bound e → L (power r) = 0) :
    L (probe x e) = 0 := by
  have init : silent L (bound e) (fun _ => 1) := by
    intro r hr hr'
    simpa only [one_mul] using h r hr hr'
  by_cases he : e = 0
  · rw [bound, if_pos he] at init
    have hh := lastMoment (shift (shift (shift (shift (shift init 2)
      (c x 2)) (c x 2)) (c x 4)) (c x 4))
    rw [show probe x e = (x^2-4) • (fun y => (y-c x 4)*((y-c x 4)*
        ((y-c x 2)*((y-c x 2)*((y-2)*1))))) by
      funext y; simp only [probe, if_pos he, Pi.smul_apply, smul_eq_mul]; ring,
      map_smul, hh, smul_zero]
  · rw [bound, if_neg he] at init
    have hh := lastMoment (shift (shift (shift (shift init x) x) (c x 3)) (c x 3))
    rw [show probe x e = (fun y => (y-c x 3)*((y-c x 3)*((y-x)*((y-x)*1)))) by
      funext y; simp only [probe, if_neg he]; ring, hh]

theorem proposal_zero (x : ℝ) (m e : ℕ) (he : m%2 = e) :
    proposal x m (probe x e) = 0 := by
  subst e
  by_cases h : m%2 = 0 <;> simp [proposal, probe, h]

private theorem on_support (x : ℝ) (m e : ℕ) (he : m%2 = e) :
    0 ≤ probe x e (c x m) := by
  unfold probe
  split
  · have hm : m%2 = 0 := by omega
    by_cases hz : m = 0
    · simp [hz]
    obtain ⟨k,hk⟩ : ∃ k : ℕ, (m:ℤ) = 2*↑k+2 := ⟨m/2-1, by omega⟩
    rw [hk, c_even, ← mul_assoc, ← sq (x^2-4)]
    positivity
  · positivity

theorem spectrum_nonneg (x : ℝ) (m e : ℕ) (he : m%2 = e) :
    0 ≤ spectrum x m (probe x e) := by
  induction m using Nat.twoStepInduction with
  | zero => subst e; norm_num [spectrum, probe]
  | one => subst e; norm_num [spectrum, probe]
  | more m ih _ =>
    rw [spectrum, LinearMap.add_apply, point_apply]
    have hn := on_support x (m+2) e he
    push_cast at hn
    exact add_nonneg (ih (by omega)) hn

theorem spectrum_contains (x : ℝ) (m e : ℕ) (he : m%2 = e)
    (k : ℕ) (hk : k%2 = e) (hkm : k ≤ m) (hk' : 2 ≤ k)
    (hz : spectrum x m (probe x e) = 0) : probe x e (c x k) = 0 := by
  induction m using Nat.twoStepInduction with
  | zero | one => omega
  | more m ih _ =>
    rw [spectrum, LinearMap.add_apply, point_apply] at hz
    have hn := on_support x (m+2) e he
    push_cast at hn
    have h' : m%2 = e := by omega
    have h₀ := spectrum_nonneg x m e h'
    by_cases h : k = m+2
    · rw [h]; push_cast; linarith
    · exact ih h' (by omega) (by linarith)

end Isolated
