import TraceComparison.Moments

/-! A cubic majorant for the split comparison. Its first three nonconstant
moments exclude rotation orders at least four from the 45/64 endpoint.
The third roots of unity are treated separately. -/

noncomputable section
namespace TraceComparison.Gap
open Projection Moments Filter Complex

def cubic (x : ℝ) : ℝ :=
  (30-7*x)/60 - x*(4-x)*(30+89*(x-2))/9600

def P (x : ℝ) : ℝ := 89*x^3 - 59*x^2 - 645*x + 834

theorem certificate (x : ℝ) :
    9600*(cubic x * H x - 1) = x*(4-x)^2*P x := by unfold cubic H P; ring

theorem squares (x : ℝ) :
    258560 * (P x - 89*x*(x-7/4)^2) = (8080*x - 14681)^2 + 107279 := by
  unfold P; ring

theorem residual {x : ℝ} (h : 0 ≤ x) : 1/4 ≤ P x := by
  have hn : 0 ≤ 89*x*(x-7/4)^2 := by positivity
  linarith only [squares x, sq_nonneg (8080*x - 14681), hn]

theorem H_upper {x : ℝ} (h : x ≤ 4) : H x ≤ 30 := by
  have hi : 30-H x = (4-x)*((x+1/2)^2 + 27/4) := by unfold H; ring
  have hn : 0 ≤ (4-x)*((x+1/2)^2 + 27/4) :=
    mul_nonneg (sub_nonneg.mpr h) (by positivity)
  linarith only [hi,hn]

def improved (x : ℝ) : ℝ := cubic x - x*(4-x)^2/1152000

theorem majorant {x : ℝ} (h0 : 0 ≤ x) (h4 : x ≤ 4) : 1 / H x ≤ improved x := by
  have hx : 0 ≤ x*(4-x)^2 := by positivity
  have h : x*(4-x)^2*(H x/120) ≤ x*(4-x)^2*P x :=
    mul_le_mul_of_nonneg_left (by linarith only [H_upper h4, residual h0]) hx
  apply (div_le_iff₀ (H_pos h0)).mpr
  unfold improved
  linarith only [certificate x,h]

variable {ι Ω Γ : Type} {L : Filter ι} {S : Sample ι Ω}

/-- Rotation orders ≥4, and infinite order. -/
theorem fourth_or_higher (R : Rotation L S)
    (h3 : Mean L S.weight (fun u => (R.char u ^ 3).re) 0)
    (ho : Orthogonal L S four) (hn : Mean L S.weight (fun _ => 1) 1) :
    Majorized L S.mass (25/96 - 1/288000) := by
  have hc (u : Ω) : (R.char u).re ^ 2 + (R.char u).im ^ 2 = 1 := by
    simpa only [normSq_apply, sq] using R.unitary u
  refine projection (f := fun u => improved (normSq (S.target u))) ho ?_ ?_ ?_
  · intro u; rw [energy_four]; exact H_pos (normSq_nonneg _)
  · intro u; rw [energy_four]
    apply majorant (normSq_nonneg _)
    rw [R.formula u]
    nlinarith [hc u, sq_nonneg ((R.char u).im)]
  · have h1 := (hn.scale (25/96 - 1/288000)).add (R.first.scale (-145079/576000))
    apply ((h1.add (R.second.scale (1801/288000))).add (h3.scale (10679/576000))).congr
    · intro u
      rw [R.formula u]
      unfold improved cubic
      simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im]
      linarith only [hc u, congrArg (fun t => t * (R.char u).re) (hc u)]
    · ring

theorem cubic_root {z : ℂ} (hu : normSq z = 1) (hz : z^3 = 1) :
    z.re = 1 ∨ z.re = -1/2 := by
  have hc : z.re^2 + z.im^2 = 1 := by simpa only [normSq_apply, sq] using hu
  have hr := congrArg Complex.re hz
  simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im, one_re] at hr
  have h : (z.re-1)*(2*z.re+1)^2 = 0 := by
    linarith only [hr, congrArg (fun t => t * z.re) hc]
  rcases mul_eq_zero.mp h with h|h
  · left; linarith
  · right; linarith only [sq_eq_zero_iff.mp h]

/-- At rotation order three the target magnitude squared is either 1 or 4. -/
theorem third (R : Rotation L S) (h3 : ∀ u, R.char u ^ 3 = 1)
    (ho : Orthogonal L S four) (hn : Mean L S.weight (fun _ => 1) 1) :
    Majorized L S.mass (7/30) := by
  refine projection (f := fun u => 7/30 - (R.char u).re/5) ho ?_ ?_ ?_
  · intro u; rw [energy_four]; exact H_pos (normSq_nonneg _)
  · intro u; rw [energy_four, R.formula u]
    rcases cubic_root (R.unitary u) (h3 u) with h|h <;> norm_num [h,H]
  · apply ((hn.scale (7/30)).add (R.first.scale (-1/5))).congr
    · intro u; ring
    · norm_num

def ThirdMoment (R : Rotation L S) : Prop :=
  (∀ u, R.char u ^ 3 = 1) ∨ Mean L S.weight (fun u => (R.char u ^ 3).re) 0

/-- Uniform separation above 45/64 for the generic comparison. -/
theorem strict_generic (A : Data ι Ω Γ) (R : Rotation A.L A.split)
    (h3 : ThirdMoment R) (part : Partition A.L A.D A.split A.off (1/2)) :
    45/64 + 1/576000 ≤ liminf A.D A.L := by
  letI := A.proper
  have hi := zero_bound A.zero A.off_orth A.off_norm
  rcases h3 with h|h
  · have hs := third R h A.split_orth A.split_norm
    have H := combine (by norm_num) (by norm_num) hs hi part
    linarith
  · have hs := fourth_or_higher R h A.split_orth A.split_norm
    have H := combine (by norm_num) (by norm_num) hs hi part
    linarith

end TraceComparison.Gap
