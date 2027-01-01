module

public import Level23.FamBinary
public import Level23.FamPoissonRational
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.NumberTheory.ModularForms.Basic

/-!
The binary theta function for an integral form of any positive level.
Uniform convergence on smaller half planes gives holomorphy. The real
Fricke identity supplies a height bound valid at every point.
-/
@[expose] public section
open Real Complex Filter Topology
open UpperHalfPlane hiding I
open scoped Manifold ModularForm MatrixGroups
namespace Level23.Artin.CubicFamily.Form
noncomputable section

variable {N : ℝ} (f : Form N)

def thetaTerm (p : ℤ × ℤ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * z * f.value p)

def theta (z : ℍ) : ℂ := ∑' p, f.thetaTerm p z

theorem norm_thetaTerm (p : ℤ × ℤ) (z : ℂ) :
    ‖f.thetaTerm p z‖ = FamPoisson.term f.A f.B f.C z.im p := by
  rw [thetaTerm, FamPoisson.term,← f.cast, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

theorem theta_vertical {t : ℝ} (ht : 0 < t) :
    f.theta ⟨I*t, by simpa using ht⟩ = (f.sum t : ℂ) := by
  rw [theta,sum,FamPoisson.theta,Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [thetaTerm,FamPoisson.term,← f.cast,Complex.ofReal_exp]
  congr 1
  dsimp
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem theta_summable (hn : 0 < N) (z : ℍ) :
    Summable fun p => f.thetaTerm p z := by
  apply summable_norm_iff.mp
  simp_rw [norm_thetaTerm]
  exact FamPoisson.summable (by exact_mod_cast f.pos) hn f.level z.im_pos

theorem term_antitone (hn : 0 < N) (p : ℤ × ℤ) :
    Antitone fun t : ℝ => FamPoisson.term f.A f.B f.C t p := by
  intro t u hu
  simp only [FamPoisson.term,← f.cast,Real.exp_le_exp]
  have h : (0 : ℝ) ≤ f.value p := by exact_mod_cast f.nonneg hn p
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left hu (by have := pi_pos; linarith)) h

theorem theta_holomorphic (hn : 0 < N) : MDiff f.theta := by
  intro z
  let U := {w : ℂ | z.im / 2 < w.im}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hz : (z : ℂ) ∈ U := half_lt_self z.im_pos
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' p, f.thetaTerm p w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (FamPoisson.summable (by exact_mod_cast f.pos) hn f.level (half_pos z.im_pos))
      (fun p => ?_) ho (fun p w hw => ?_)
    · unfold thetaTerm
      fun_prop
    · rw [norm_thetaTerm]
      exact f.term_antitone hn p (le_of_lt hw)
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  refine (hd.differentiableAt (ho.mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp only [Function.comp_apply,ofComplex_apply_of_im_pos hw,theta]

theorem sum_pos (hn : 0 < N) {t : ℝ} (ht : 0 < t) : 0 < f.sum t :=
  (FamPoisson.summable (by exact_mod_cast f.pos) hn f.level ht).tsum_pos
    (fun p => (Real.exp_pos _).le) 0 (Real.exp_pos _)

theorem theta_nonzero_at_I (hn : 0 < N) : f.theta UpperHalfPlane.I ≠ 0 := by
  have he := f.theta_vertical (t := 1) one_pos
  have hz : (⟨I*(1:ℝ), by simp⟩ : ℍ) = UpperHalfPlane.I := by ext; simp
  rw [hz] at he
  rw [he]
  exact Complex.ofReal_ne_zero.mpr (f.sum_pos hn one_pos).ne'

theorem theta_norm_le (hn : 0 < N) (z : ℍ) : ‖f.theta z‖ ≤ f.sum z.im := by
  have hs := norm_tsum_le_tsum_norm (f.theta_summable hn z).norm
  simp_rw [norm_thetaTerm] at hs
  exact hs

theorem sum_decreasing (hn : 0 < N) {t u : ℝ} (ht : 0 < t) (hu : t ≤ u) :
    f.sum u ≤ f.sum t :=
  (FamPoisson.summable (by exact_mod_cast f.pos) hn f.level (ht.trans_le hu)).tsum_le_tsum
    (fun p => f.term_antitone hn p hu)
    (FamPoisson.summable (by exact_mod_cast f.pos) hn f.level ht)

/-- A bound uniform in the real coordinate, also as the height tends to zero. -/
theorem theta_bound (hn : 0 < N) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℍ, ‖f.theta z‖ ≤ K * (1 + 1 / z.im) := by
  let K := max (f.sum 1) (f.sum (1/N) / Real.sqrt N)
  have hk : 0 < K := (f.sum_pos hn one_pos).trans_le (le_max_left _ _)
  refine ⟨K,hk,fun z => (f.theta_norm_le hn z).trans ?_⟩
  have hz := z.im_pos
  rcases le_total 1 z.im with h|h
  · exact (f.sum_decreasing hn one_pos h).trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right hk.le (by simp [hz.le])))
  · have h' : 1/N ≤ 1/(N*z.im) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_right hn.le h)
    have h₀ := f.sum_decreasing hn (by positivity) h'
    rw [f.inversion hn hz] at h₀
    have hu : f.sum z.im * z.im ≤ K := by
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ (by positivity)]
      linarith only [h₀]
    calc
      _ ≤ K * (1/z.im) := by rw [← mul_div_assoc,mul_one,le_div_iff₀ hz]; exact hu
      _ ≤ K * (1 + 1/z.im) := by gcongr; linarith

end
end Level23.Artin.CubicFamily.Form
