module
public import Level23.SplZetaSeries
public import Level23.SplAnalytic

/-! Exact ideal counts in the normal closure for every positive norm.
The series on the ordinary half-plane comes directly from the counts. -/
@[expose] public section
open NumberField PowerSeries Level23.IdealSieve
open scoped Classical
local infixl:70 " ⍟ " => LSeries.convolution
namespace Level23.Artin.CubicFamily.Split
noncomputable section

section
variable (K : Type) [Field K] [NumberField K] (f : ArithmeticFunction ℂ)
  (expansion_inverse : ∀ p : ℕ, ∀ [Fact p.Prime], expansion f p *
    (∏ I ∈ IdealSieve.above K p, (1 - X ^ I.inertiaDeg ℤ : PowerSeries ℂ)) = 1)
  (hf : f.IsMultiplicative)

include expansion_inverse

theorem count_prime_power_mul {a p : ℕ} [hp : Fact p.Prime] (ha : ¬ p ∣ a) (k : ℕ) :
    (count K (p^k * a) : ℂ) = (count K a : ℂ) * f (p^k) := by
  have he := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (remove_all K ha)
  simp only [map_mul,map_prod,map_sub,map_one,map_pow,PowerSeries.map_X,
    PowerSeries.map_C,Int.coe_castRingHom] at he
  have ht := congrArg (fun x : PowerSeries ℂ => x * expansion f p) he
  rw [mul_assoc,mul_comm _ (expansion _ _),expansion_inverse p,mul_one] at ht
  have h := congrArg (PowerSeries.coeff k) ht
  rw [coeff_map,coeff_mk,coeff_C_mul,expansion,coeff_mk] at h
  exact h

include hf in
theorem count_by_expansion (n : ℕ) (hn : 0 < n) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) = f n := by
  rw [← Int.cast_natCast]
  change (count K n : ℂ) = _
  induction n using Nat.recOnPrimePow with
  | zero => exact (lt_irrefl _ hn).elim
  | one => rw [count_one,Int.cast_one,hf.1]
  | prime_pow_mul a p k hp ha _ ih =>
    have : Fact p.Prime := ⟨hp⟩
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun he ↦ ha (he.symm ▸ dvd_zero p))
    rw [count_prime_power_mul K f expansion_inverse ha k,ih ha0,
      hf.2 ((hp.coprime_iff_not_dvd.mpr ha).pow_left k),mul_comm]

end

variable (m : Parameter)

theorem splitting_count (n : ℕ) (hn : 0 < n) :
    (Nat.card {I : Ideal (𝓞 (L m)) // Ideal.absNorm I = n} : ℂ) = coefficients m n :=
  count_by_expansion (L m) _ (expansion_inverse m) (coefficients_multiplicative m) n hn

theorem splitting_count_convolution (n : ℕ) (hn : 0 < n) :
    (Nat.card {I : Ideal (𝓞 (L m)) // Ideal.absNorm I = n} : ℂ) =
      let a := fun k : ℕ => (fourier m (disc m) k : ℂ)
      ((1 ⍟ (fun k : ℕ => nebentypus (disc m) k)) ⍟ (a ⍟ a)) n := by
  rw [splitting_count m n hn]
  simp only [LSeries.convolution,ArithmeticFunction.toArithmeticFunction_eq_self]
  rfl

def splittingZeta (s : ℂ) :=
  (riemannZeta s * signL m s) * ordinary m (disc m) (level m) s ^ 2

def splittingCompleted (s : ℂ) :=
  (completedRiemannZeta s * signCompleted m s) * complete m (disc m) (level m) s ^ 2

variable {m} (h : System m)

include h

theorem splitting_series {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => Nat.card {I : Ideal (𝓞 (L m)) // Ideal.absNorm I = n}) s
      (splittingZeta m s) := by
  let : NeZero (disc m).natAbs := ⟨(level_pos m).ne'⟩
  have hχ := ((nebentypus (disc m)).LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  have ha := h.analytic.series s hs
  have hc := ((LSeriesHasSum_one hs).convolution hχ).convolution (ha.convolution ha)
  rw [splittingZeta,pow_two,signL,DirichletCharacter.LFunction_eq_LSeries _ hs]
  refine (LSeriesHasSum_congr _ _ ?_).mp hc
  intro n hn
  exact (splitting_count_convolution m n (Nat.pos_of_ne_zero hn)).symm

theorem splitting_dedekind {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (L m) s = (riemannZeta s * signL m s) * ordinary m (disc m) (level m) s ^ 2 :=
  (splitting_series h hs).LSeries_eq

end
end Level23.Artin.CubicFamily.Split
