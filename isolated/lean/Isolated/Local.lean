import Isolated.Probe
import Isolated.Small

/-! # Exact classification for finite positive sums of one parity -/
noncomputable section
namespace Isolated

/-- Admissibility on the diagonal, in the squared-trace coordinate. -/
def admits (x : ℝ) (m : ℕ) : Prop :=
  m ≤ 4 ∨ ordinary x ∨ (x^2 = 2 ∧ allowed m)

theorem all_powers {x : ℝ} {m : ℕ} (h : admits x m) (r : ℤ) :
    hit (c x r) m := by
  rcases h with h | h | ⟨h, ha⟩
  · exact hit_low _ _ h
  · exact hit_ordinary _ (ordinary_pow h r) _
  rcases fourth_pow h r with h'|h'
  · exact hit_ordinary _ h' _
  · unfold hit cand
    rw [h']
    exact (four m _ h').mpr ha

private def golden (x : ℝ) := (x^2)^2 - 3*x^2 + 1 = 0

private theorem nodes (x : ℝ) (m e : ℕ) (he : m%2 = e) (hm : 5 ≤ m)
    (hz : spectrum x m (probe x e) = 0) : ordinary x ∨ x^2 = 2 ∨ golden x := by
  unfold ordinary golden
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · have h := spectrum_contains x m 0 he 6 rfl (by omega) (by decide) hz
    norm_num only [Nat.cast_ofNat, probe, if_true] at h
    rw [show c x 6 - 2 = (x^2-4)*(x^2-1)^2 by rw [c_six]; ring,
        show c x 6 - c x 2 = x^2*(x^2-4)*(x^2-2) by rw [c_six,c_two]; ring,
        show c x 6 - c x 4 = (x^2-4)*((x^2)^2-3*x^2+1) by rw [c_six,c_four]; ring] at h
    simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at h
    simp only [sq_eq_zero_iff]
    tauto
  · have h := spectrum_contains x m 1 he 5 rfl hm (by decide) hz
    norm_num only [Nat.cast_ofNat, probe, one_ne_zero, if_false] at h
    rw [show c x 5 - x = x*(x^2-4)*(x^2-1) by rw [c_five]; ring,
        show c x 5 - c x 3 = x*(x^2-4)*(x^2-2) by rw [c_five,c_three]; ring] at h
    simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at h
    simp only [sq_eq_zero_iff]
    tauto

variable {ι : Type*} (s : Finset ι) (d : ι → ℕ)

/-- Repeated values of d model arbitrary integral multiplicities. -/
def sumHit (x : ℝ) := (∑ i ∈ s, p x (d i)) = ∑ i ∈ s, cand x (d i)

/-- The r=0 test is automatic and negative powers are redundant. -/
def shortTest (x : ℝ) (e : ℕ) :=
  ∀ r : ℤ, 1 ≤ r → r ≤ bound e → sumHit s d (c x r)

theorem reflect_hit {e : ℕ} (he : ∀ i ∈ s, d i%2 = e)
    (x : ℝ) (h : sumHit s d x) : sumHit s d (-x) := by
  unfold sumHit at *
  calc
    _ = ∑ i ∈ s, (-1:ℝ)^e * p x (d i) := by
      exact Finset.sum_congr rfl fun i hi => by rw [p_sign, he i hi]
    _ = ∑ i ∈ s, (-1:ℝ)^e * cand x (d i) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, h]
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [cand_sign, he i hi]

private theorem vanish {e : ℕ} (he : ∀ i ∈ s, d i%2 = e)
    (x : ℝ) (h : shortTest s d x e) :
    ∀ i ∈ s, spectrum x (d i) (probe x e) = 0 := by
  let L : TestMap := (∑ i ∈ s, spectrum x (d i)) - ∑ i ∈ s, proposal x (d i)
  have heq : ∀ r : ℤ, -(bound e : ℤ) ≤ r → r ≤ bound e → L (power r) = 0 := by
    intro r hr hr'
    simp only [L, LinearMap.sub_apply, LinearMap.sum_apply, spectrum_power,
      proposal_power, sub_eq_zero]
    rcases lt_trichotomy r 0 with hneg|rfl|hpos
    · simpa only [sumHit, c_neg] using h (-r) (by omega) (by omega)
    · rw [c_zero]
      exact Finset.sum_congr rfl fun i _ => hit_two (d i)
    · exact h r (by omega) hr'
  have hz := test_zero x e L heq
  unfold L at hz
  rw [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_eq_zero (s := s) (f := fun i => proposal x (d i) (probe x e))
      (fun i hi => proposal_zero x _ _ (he i hi)), sub_zero] at hz
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i hi => spectrum_nonneg x _ _ (he i hi)).mp hz

private theorem noGold {e : ℕ} (he : ∀ i ∈ s, d i%2 = e)
    (x : ℝ) (h : shortTest s d x e) (hg : golden x) (i : ι) (hi : i ∈ s)
    (hm : 5 ≤ d i) : False := by
  have hb : (2:ℤ) ≤ bound e := by unfold bound; split <;> norm_num
  have hx : sumHit s d x := by simpa using h 1 (by decide) (by omega)
  unfold golden at hg
  obtain ⟨y,hy,hpos,hyh⟩ : ∃ y : ℝ, y^2 = y+1 ∧ 1 < y ∧ sumHit s d y := by
    by_cases hlt : x^2 < 1
    · refine ⟨-(x^2-2), by linear_combination hg, by linarith, ?_⟩
      apply reflect_hit s d he
      simpa only [c_two] using h 2 (by decide) hb
    · have hbig : 2 < x^2 := by
        by_contra! hle
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_gt hlt))
          (sub_nonpos.mpr hle)]
      refine ⟨x^2-1, by linear_combination hg, by linarith, ?_⟩
      rcases eq_or_eq_neg_of_sq_eq_sq (x^2-1) x (by linear_combination hg) with h'|h'
      · rwa [h']
      · rw [h']; exact reflect_hit s d he x hx
  refine (ne_of_lt (Finset.sum_lt_sum (s := s) (f := fun j => p y (d j))
    (g := fun j => cand y (d j)) ?_ ⟨i,hi,five_all _ hm y hy hpos⟩)) hyh
  intro j _
  by_cases hj : d j ≤ 4
  · exact le_of_eq (hit_low y _ hj)
  · exact le_of_lt (five_all _ (by omega : 5 ≤ d j) y hy hpos)

private theorem fourth_sum {e : ℕ} (he : ∀ i ∈ s, d i%2 = e)
    (x : ℝ) (hx : x^2 = 2) (h : sumHit s d x) : ∀ i ∈ s, allowed (d i) := by
  have ha : |x|^2 = 2 := by rwa [sq_abs]
  have hp : 0 < |x| := abs_pos.mpr (by intro h0; rw [h0] at hx; norm_num at hx)
  have hh : sumHit s d |x| := by
    rcases le_total 0 x with h'|h'
    · rwa [abs_of_nonneg h']
    · rw [abs_of_nonpos h']; exact reflect_hit s d he _ h
  have hle (j : ι) : p |x| (d j) ≤ cand |x| (d j) := by
    rw [cand, ha]; exact four_le _ _ ha hp
  intro i hi
  apply (four _ _ ha).mp
  rw [← ha]
  change hit |x| (d i)
  by_contra hne
  exact (ne_of_lt (Finset.sum_lt_sum (s := s) (f := fun j => p |x| (d j))
    (g := fun j => cand |x| (d j)) (fun j _ => hle j)
    ⟨i,hi,lt_of_le_of_ne (hle i) hne⟩)) hh

/-- At most five powers suffice, including for direct sums with repetitions.
There is no bound on the number of summands or on their degrees. -/
theorem finite_test {e : ℕ} (he : ∀ i ∈ s, d i%2 = e) (x : ℝ) :
    shortTest s d x e ↔ ∀ i ∈ s, admits x (d i) := by
  constructor
  · intro h i hi
    by_cases hl : d i ≤ 4
    · exact Or.inl hl
    have hm : 5 ≤ d i := by omega
    rcases nodes x _ _ (he i hi) hm (vanish s d he x h i hi) with ho|hf|hg
    · exact Or.inr (Or.inl ho)
    · have h1 : (1:ℤ) ≤ bound e := by unfold bound; split <;> norm_num
      have hh : sumHit s d x := by simpa using h 1 (by decide) h1
      exact Or.inr (Or.inr ⟨hf,fourth_sum s d he x hf hh i hi⟩)
    · exact (noGold s d he x h hg i hi hm).elim
  · intro h r _ _
    exact Finset.sum_congr rfl fun i hi => all_powers (h i hi) r

theorem finite_to_all {e : ℕ} (he : ∀ i ∈ s, d i%2 = e) (x : ℝ) :
    shortTest s d x e ↔ ∀ r : ℤ, sumHit s d (c x r) := by
  constructor
  · intro h r
    exact Finset.sum_congr rfl fun i hi => all_powers ((finite_test s d he x).mp h i hi) r
  · exact fun h r _ _ => h r

theorem diagonal_iff (x : ℝ) (m : ℕ) :
    (∀ r : ℤ, hit (c x r) m) ↔ admits x m := by
  have h := (finite_to_all {m} id (e := m%2) (by simp) x).symm.trans
    (finite_test {m} id (e := m%2) (by simp) x)
  simpa only [sumHit, hit, Finset.sum_singleton, id_eq, Finset.mem_singleton,
    forall_eq] using h

end Isolated
