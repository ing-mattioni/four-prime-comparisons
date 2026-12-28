import Isolated.Realization
import Isolated.Order
import Isolated.Perm
import Isolated.Certificate

/-!
# Spectral statements with explicit lists

Agreement means equality of the unordered lists with multiplicities.
The local and cofinite candidate tests take only the two normalized pairs
and their common scalar. The proposed-family theorem also needs extraction.
-/
noncomputable section
namespace Isolated.Parameter
open Euler Filter

variable {x z : ℝ} (u : Pair x) (q : Pair z)

theorem local_spectrum (ha : x = z ∨ paired x z) {b : ℂ} (hb : b ≠ 0) (m : ℕ) :
    (∀ i ≤ count m, (poly (scale b (sym u m))).coeff i =
      (poly (scale b (row u q (Fusion.v m)))).coeff i) ↔
    (scale b (sym u m)).Perm (scale b (row u q (Fusion.v m))) := by
  rw [local_euler u q ha hb, iff_perm]
  simp [scale,sym_length,row_length]

/-- At the diagonal the only extra possible ratio has order four. -/
theorem diagonal_spectrum {b : ℂ} (hb : b ≠ 0) (m : ℕ) (hm : 5 ≤ m) :
    (scale b (sym u m)).Perm (scale b (row u u (Fusion.v m))) ↔
    ((u.a/u.b)^1=1 ∨ (u.a/u.b)^2=1 ∨ (u.a/u.b)^3=1) ∨
    (((u.a/u.b)^4=1 ∧ (u.a/u.b)^2≠1) ∧ m ∈ E) := by
  rw [← iff_perm _ _ (by simp [scale,sym_length,row_length]), euler_iff _ _ hb,
    candidate_local (Or.inl rfl), ← ordinary_iff u.mul u.add, ← fourth_iff u.mul u.add]
  simp [admits,allowed,E,show ¬m ≤ 4 by omega]

/-- The degree-eleven false positive is realized by actual complex lists. -/
theorem first_insufficient :
    ∃ (y : ℝ) (w : Pair y), 0 < y ∧ y < 1/2 ∧
      (poly (sym w 11)).coeff 1 = (poly (row w w (Fusion.v 11))).coeff 1 ∧
      ¬ (sym w 11).Perm (row w w (Fusion.v 11)) := by
  obtain ⟨y,hy,hy',h1,h2⟩ := eleven_counterexample
  obtain ⟨w⟩ := exists_pair y
  have hp (n : ℕ) : tr (sym w 11) n = tr (row w w (Fusion.v 11)) n ↔
      hit (c y n) 11 := by
    rw [sym_tr,row_tr _ _ _ (Fusion.nonneg _),on_diagonal,Complex.ofReal_inj]
    rfl
  refine ⟨y,w,hy,hy',?_,?_⟩
  · apply (prefix_iff _ _ 1).mpr _ 1 le_rfl
    intro n hn hn'
    rw [show n=1 by omega, hp]
    simpa [hit,cand] using h1
  · intro h
    have H := (iff_perm _ _ h.length_eq).mpr h
    have ht := (prefix_iff (sym w 11) (row w w (Fusion.v 11)) 2).mp (fun i _ => by rw [H]) 2 (by decide) le_rfl
    apply h2
    simpa [hit,cand,c_two] using (hp 2).mp ht

variable {V : Type*} {X Z : V → ℝ} (U : ∀ a, Pair (X a)) (Q : ∀ a, Pair (Z a))
    (b : V → ℂ)

def spectralDegrees : Set ℕ := {m | 5 ≤ m ∧ ∀ᶠ a in cofinite,
    (scale (b a) (sym (U a) m)).Perm
      (scale (b a) (row (U a) (Q a) (Fusion.v m)))}

theorem spectral_eq (hb : ∀ᶠ a in cofinite, b a ≠ 0) :
    spectralDegrees U Q b = degrees X Z := by
  ext m
  apply and_congr_right
  intro _
  apply eventually_congr
  filter_upwards [hb] with a ha
  rw [← iff_perm _ _ (by simp [scale,sym_length,row_length]), euler_iff _ _ ha]

theorem spectral_trichotomy (ha : aligned X Z) (hb : ∀ᶠ a in cofinite, b a ≠ 0) :
    spectralDegrees U Q b = spectralDegrees Q U b ∧
    (spectralDegrees U Q b = ∅ ∨ spectralDegrees U Q b = E ∨
      spectralDegrees U Q b = full) := by
  rw [spectral_eq U Q b hb, spectral_eq Q U b hb]
  exact candidate_trichotomy X Z ha

/-- Identify the spectral tests with any degree set satisfying the bridge. -/
theorem lift_set {A : Set ℕ} (ha : aligned X Z) (hb : ∀ᶠ a in cofinite, b a ≠ 0)
    (h : Bridge.Inputs X Z A) : A = spectralDegrees U Q b := by
  rw [Bridge.identify ha h, spectral_eq U Q b hb, degrees_eq _ _ ha]

/-- With the analytic extraction hypothesis, compare a proposed family
of the correct rank with the explicit normalized symmetric power. -/
theorem proposed (r : V → List ℂ) {k e : ℕ} (he : e ≤ 1) (ha : aligned X Z)
    (hb : ∀ᶠ a in cofinite, b a ≠ 0)
    (hr : ∀ᶠ a in cofinite, (r a).length = 2*k+e+1)
    (hex : Certificate.extraction X Z b
      (fun a => scale (b a) (sym (U a) (2*k+e))) r k e) :
    (∀ᶠ a in cofinite, ∀ i ≤ count (2*k+e),
      (poly (scale (b a) (sym (U a) (2*k+e)))).coeff i = (poly (r a)).coeff i) ↔
    ∀ᶠ a in cofinite, (scale (b a) (sym (U a) (2*k+e))).Perm (r a) := by
  refine (Certificate.certify X Z b _ r he ha hb
    (Eventually.of_forall fun a => sym_rep (U a) (b a) _) hex).trans ?_
  apply eventually_congr
  filter_upwards [hr] with a h
  exact iff_perm _ _ (by simp [scale,sym_length,h])

end Isolated.Parameter
