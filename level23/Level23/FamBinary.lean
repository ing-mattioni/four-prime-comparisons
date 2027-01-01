module
public import Level23.FamPoisson
public import Level23.FamMellin

/-! Regroup the two-dimensional Poisson identity by positive integral values. -/
@[expose] public section
open NumberField
open scoped Classical nonZeroDivisors
namespace Level23.Artin.CubicFamily
noncomputable section

structure Form (N : ℝ) where
  A : ℤ
  B : ℤ
  C : ℤ
  pos : 0 < A
  level : 4 * (A : ℝ) * C - (B : ℝ)^2 = N

namespace Form
variable {N : ℝ} (f : Form N)
def value (p : ℤ × ℤ) := f.A*p.1^2 + f.B*p.1*p.2 + f.C*p.2^2
def count (n : ℕ) := Nat.card {p : ℤ × ℤ // f.value p = (n:ℤ)}
def sum (t : ℝ) := FamPoisson.theta f.A f.B f.C t

theorem cast (p : ℤ × ℤ) : (f.value p : ℝ) = FamPoisson.Q f.A f.B f.C p := by
  simp [value,FamPoisson.Q]

theorem strict (hn : 0 < N) (p : ℤ × ℤ) (hp : p ≠ 0) : 0 < f.value p := by
  have ha := f.pos
  have ha' : 0 < (f.A : ℝ) := by exact_mod_cast ha
  have hc := FamPoisson.right_pos ha' hn f.level
  have h := FamPoisson.lower_bound ha' hn f.level p
  have aux : 0 < N / (4*(f.C:ℝ)) * (p.1 : ℝ)^2 + N / (4*(f.A:ℝ)) * (p.2 : ℝ)^2 := by
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
      positivity
    · positivity
  rw [← f.cast] at h
  have : 0 < (f.value p : ℝ) := by linarith
  exact_mod_cast this

theorem nonneg (hn : 0 < N) (p : ℤ × ℤ) : 0 ≤ f.value p := by
  rcases eq_or_ne p 0 with rfl|hp
  · simp [value]
  exact (f.strict hn p hp).le

theorem vanishes (hn : 0 < N) (p : ℤ × ℤ) : f.value p = 0 ↔ p = 0 := by
  refine ⟨fun h => by_contra fun hp => (f.strict hn p hp).ne' h, ?_⟩
  rintro rfl
  simp [value]

theorem count_zero (hn : 0 < N) : f.count 0 = 1 := by
  simp [count,f.vanishes hn]

theorem inversion (hn : 0 < N) {t : ℝ} (ht : 0 < t) :
    f.sum (1/(N*t)) = Real.sqrt N * t * f.sum t :=
  FamPoisson.fricke (by exact_mod_cast f.pos) hn f.level ht

theorem expansion (hn : 0 < N) {t : ℝ} (ht : 0 < t)
    (hfin : ∀ n : ℕ, 0 < n → Finite {p : ℤ × ℤ // f.value p = (n:ℤ)}) :
    HasSum (fun n : ℕ => (f.count n : ℂ) * ↑(Real.exp (-2 * Real.pi * t * n)))
      (f.sum t : ℂ) := by
  let φ := fun p => (f.value p).toNat
  have hφ (p : ℤ × ℤ) (n : ℕ) : φ p = n ↔ f.value p = (n:ℤ) := by
    have := f.nonneg hn p
    unfold φ
    omega
  have hc := FamPoisson.summable (by exact_mod_cast f.pos) hn f.level ht
  have hh : HasSum (fun p => (FamPoisson.term f.A f.B f.C t p : ℂ)) (f.sum t : ℂ) :=
    Complex.ofRealCLM.hasSum hc.hasSum
  have e := (Equiv.sigmaFiberEquiv φ).hasSum_iff.mpr hh
  refine e.sigma fun n => ?_
  let g : {p // φ p = n} ≃ {p : ℤ × ℤ // f.value p = (n:ℤ)} :=
    Equiv.subtypeEquivRight (fun p => hφ p n)
  have hf : Finite {p : ℤ × ℤ // f.value p = (n:ℤ)} := by
    rcases eq_or_ne n 0 with rfl|h
    · simp [f.vanishes hn]
      exact Finite.of_injective (fun _ => ()) (by intro a b _; exact Subtype.ext (a.property.trans b.property.symm))
    exact hfin n (Nat.pos_of_ne_zero h)
  let _ := Fintype.ofFinite {p : ℤ × ℤ // f.value p = (n:ℤ)}
  rw [← g.symm.hasSum_iff]
  have hv := hasSum_fintype (fun _ : {p : ℤ × ℤ // f.value p = (n:ℤ)} =>
      (Real.exp (-2 * Real.pi * t * n) : ℂ))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hv
  refine hv.congr_fun ?_
  intro p
  change (FamPoisson.term f.A f.B f.C t p.val : ℂ) = _
  rw [FamPoisson.term,← f.cast,p.property,Int.cast_natCast]

end Form
end
end Level23.Artin.CubicFamily
