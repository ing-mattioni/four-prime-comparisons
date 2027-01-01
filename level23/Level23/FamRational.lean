module
public import Level23.FamGaussSupport
public import Level23.FamPoissonRational

/-! Fricke duality with the additional additive twist a/c.
The integral substitution by J absorbs the discriminant without losing any
frequency, by the support theorem for the shifted Gauss sums. -/
@[expose] public section
open Level23.FamPoisson
namespace Level23.Artin.CubicFamily.Form
noncomputable section

variable {N : ℕ} (f : Form (N : ℝ))

theorem rational (hn : 0 < N) {t : ℝ} (ht : 0<t) (a d : ℤ) (c : ℕ) [NeZero c]
    (hc : N ∣ c) (had : (a : ZMod c) * d = 1) :
    (∑' p, ratTerm f.A f.B f.C a c t p) = Complex.ofReal (1 / ((c:ℝ)^2 * Real.sqrt N * t)) *
      (gaussBinary f.A f.B f.C a c * ∑' p, ratTerm f.A f.B f.C (-d) c (1/((c:ℝ)^2*t)) p) := by
  have hn' : 0 < (N:ℝ) := by positivity
  rw [FamPoisson.rational f.pos hn' f.level ht]
  congr 1
  rw [← tsum_mul_left]
  let g (q : ℤ × ℤ) := (term f.A f.B f.C (1/((N:ℝ)*c^2*t)) q : ℂ) * gauss f.A f.B f.C a c q
  have hs : Function.support g ⊆ Set.range f.J := by
    intro q hq
    apply f.in_range a c hn hc q
    intro he
    exact hq (by simp [g,he])
  rw [← (f.J_inj hn).tsum_eq hs]
  apply tsum_congr
  intro p
  dsimp only [g]
  have e : term f.A f.B f.C (1/((N:ℝ)*c^2*t)) (f.J p) = term f.A f.B f.C (1/((c:ℝ)^2*t)) p := by
    rw [term,term,← f.cast,← f.cast,f.value_J,Int.cast_mul,Int.cast_natCast]
    congr 1
    field_simp
  rw [e,f.square_phase a c d had,ratTerm_std,Int.cast_neg,mul_left_comm]

end
end Level23.Artin.CubicFamily.Form
