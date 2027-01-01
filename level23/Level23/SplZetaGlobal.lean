module
public import Level23.SplZetaCount
public import Level23.SplSignReflection

/-! The completed Dedekind zeta function of the normal closure.
All finite and infinite factors use the actual ring of integers,
signature and absolute discriminant. -/
@[expose] public section
open NumberField NumberField.InfinitePlace Complex Filter Topology
open Level23.Reciprocity
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section

variable (m : Parameter)

theorem totally_complex : IsTotallyComplex (L m) := by
  let _ := imaginary m
  exact isTotallyComplex_of_algebra (E m) (L m)

theorem splitting_signature :
    nrRealPlaces (L m) = 0 ∧ nrComplexPlaces (L m) = 3 := by
  let _ := totally_complex m
  have he := IsTotallyComplex.finrank (L m)
  rw [degree] at he
  exact ⟨IsTotallyComplex.nrRealPlaces_eq_zero _,by omega⟩

theorem splitting_scale (s : ℂ) :
    dedekindScale (L m) s = ((↑(Real.sqrt (level m)) : ℂ) ^ s * Gammaℂ s)^3 := by
  rw [dedekindScale,Geom.splitting_discriminant,(splitting_signature m).1,
    (splitting_signature m).2,pow_zero,one_mul,Nat.cast_pow,
    ← natCast_cpow_natCast_mul,cpow_nat_mul,Geom.normalize_level,mul_pow]

open Polynomial in
def splittingFactors : Factors where
  poly p := (∏ I ∈ IdealSieve.above (L m) p.val,
    (1 - X ^ I.inertiaDeg ℤ : ℤ[X])).map (Int.castRingHom ℂ)
  scale := dedekindScale (L m)

theorem splitting_poly (p : Nat.Primes) :
    (splittingFactors m).poly p =
      (lineM.poly p * (signFactors m).poly p) * (galoisFactors m).poly p ^ 2 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  simp only [splittingFactors,signFactors,line_poly,galoisFactors,
    determinant_eq m p (determinant_spec m p).choose_spec]
  exact splitting_complex_factor m p.val

theorem splitting_arch (s : ℂ) :
    (splittingFactors m).scale s =
      (lineM.scale s * (signFactors m).scale s) * (galoisFactors m).scale s ^ 2 := by
  simp only [splittingFactors,signFactors,line_scale,galoisFactors,splitting_scale,
    Gammaℝ_mul_Gammaℝ_add_one]
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  ring

variable {m} (h : System m)

include h

theorem splitting_reflection (s : ℂ) : splittingCompleted m (1-s) = splittingCompleted m s := by
  rw [splittingCompleted,splittingCompleted,h.analytic.reflection,sign_reflection,
    completedRiemannZeta_one_sub]

theorem splitting_completion {s : ℂ} (hs : 1 < s.re) :
    splittingCompleted m s = dedekindScale (L m) s * splittingZeta m s := by
  rw [splittingCompleted,splittingZeta,line_continues.completion s hs,
    (sign_continues m).completion s hs,h.comparison.galois_cont.completion s hs]
  change _ = (splittingFactors m).scale s * _
  rw [splitting_arch]
  ring

theorem splitting_completed_dedekind {s : ℂ} (hs : 1 < s.re) :
    splittingCompleted m s = dedekindScale (L m) s * dedekindZeta (L m) s := by
  rw [splitting_completion h hs,splitting_dedekind h hs]
  rfl

theorem splitting_continues :
    (splittingFactors m).Continues (splittingZeta m) (splittingCompleted m) := by
  have hz := line_continues
  have hχ := sign_continues m
  have ha := h.comparison.galois_cont
  refine ⟨(hz.ordinary.mul hχ.ordinary).mul ha.ordinary.pow,
    (hz.completed.mul hχ.completed).mul ha.completed.pow,?_,
    fun _ hs => splitting_completion h hs⟩
  intro s hs
  have ht := ((hz.product s hs).mul (hχ.product s hs)).mul
    ((ha.product s hs).mul (ha.product s hs))
  rw [splittingZeta,pow_two]
  convert ht using 1
  funext p
  simp only [Factors.localValue,splitting_poly,Polynomial.eval_mul,mul_inv,pow_two]

theorem splitting_unique {Z Λ : ℂ → ℂ} (hz : Meromorphic Z) (hl : Meromorphic Λ)
    (hZ : ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta (L m) s)
    (hΛ : ∀ s : ℂ, 1 < s.re → Λ s = dedekindScale (L m) s * Z s) :
    normal Z = normal (splittingZeta m) ∧ normal Λ = normal (splittingCompleted m) := by
  refine ⟨normal_unique hz (splitting_continues h).ordinary (b := 1) ?_,
    normal_unique hl (splitting_continues h).completed (b := 1) ?_⟩
  · intro s hs
    rw [hZ _ hs,splitting_dedekind h hs]
    rfl
  intro s hs
  rw [hΛ _ hs,hZ _ hs,splitting_completed_dedekind h hs]

theorem splitting_germs {Z Λ : ℂ → ℂ} (hz : Meromorphic Z) (hl : Meromorphic Λ)
    (hZ : ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta (L m) s)
    (hΛ : ∀ s : ℂ, 1 < s.re → Λ s = dedekindScale (L m) s * Z s)
    (s : ℂ) :
    Z =ᶠ[𝓝[≠] s] (riemannZeta * signL m) * ordinary m (disc m) (level m) ^ 2 ∧
    Λ =ᶠ[𝓝[≠] s] (completedRiemannZeta * signCompleted m) * complete m (disc m) (level m) ^ 2 := by
  obtain ⟨ho,hc⟩ := splitting_unique h hz hl hZ hΛ
  have a := (normal_germ hz s).symm
  have b := (normal_germ hl s).symm
  rw [ho] at a
  rw [hc] at b
  exact ⟨a.trans (normal_germ (splitting_continues h).ordinary s),
    b.trans (normal_germ (splitting_continues h).completed s)⟩

end
end Level23.Artin.CubicFamily.Split
