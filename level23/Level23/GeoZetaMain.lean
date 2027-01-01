module
public import Level23.GeoZetaCount
public import Level23.FamComparison
public import Level23.HZeroZeta
public import Level23.ZetaConvolution

/-! The series of integral ideals of the cubic field and its meromorphic
continuation. The completion uses one real and one complex gamma factor.
The value of the plane factor at one is recovered from the independent
Dedekind zeta residue of Mathlib. -/
@[expose] public section
open NumberField Complex Filter Topology Level23.Reciprocity
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter)

def fieldZeta (s : ℂ) := riemannZeta s * ordinary m (disc m) (level m) s

def fieldCompleted (s : ℂ) := completedRiemannZeta s * complete m (disc m) (level m) s

def fieldScale (s : ℂ) :=
  (↑(Real.sqrt (level m)) : ℂ) ^ s * (Gammaℝ s * Gammaℂ s)

open Polynomial in
def fieldFactors : Factors where
  poly p := (∏ P ∈ IdealSieve.above (Geom.F m) p.val,
    (1 - X ^ P.inertiaDeg ℤ : ℤ[X])).map (Int.castRingHom ℂ)
  scale := fieldScale m

structure CubicZeta : Prop where
  local_factors : CubicIdealFactors m
  count : ∀ n : ℕ, 0 < n →
    (Nat.card {I : Ideal (𝓞 (Geom.F m)) // Ideal.absNorm I = n} : ℤ) =
      ∑ d ∈ n.divisors, fourier m (disc m) d
  series : ∀ s : ℂ, 1 < s.re →
    LSeriesHasSum (fun n => Nat.card {I : Ideal (𝓞 (Geom.F m)) // Ideal.absNorm I = n}) s
      (riemannZeta s * ordinary m (disc m) (level m) s)
  factorization : ∀ s : ℂ, 1 < s.re →
    dedekindZeta (Geom.F m) s = riemannZeta s * ordinary m (disc m) (level m) s
  completion : ∀ s : ℂ, 1 < s.re →
    fieldCompleted m s = fieldScale m s * dedekindZeta (Geom.F m) s
  continuation : (fieldFactors m).Continues (fieldZeta m) (fieldCompleted m)
  reflection : ∀ s, fieldCompleted m (1-s) = fieldCompleted m s
  residue : Tendsto (fun s : ℂ => (s-1) * fieldZeta m s) (𝓝[≠] 1)
    (𝓝 (dedekindZeta_residue (Geom.F m) : ℂ))
  special_value : ordinary m (disc m) (level m) 1 = (dedekindZeta_residue (Geom.F m) : ℂ)
  nonvanishing : ordinary m (disc m) (level m) 1 ≠ 0

namespace System
variable {m} (h : System m) (hlocal : CubicIdealFactors m)
include h

theorem fieldZeta_residue :
    Tendsto (fun s : ℂ => (s-1) * fieldZeta m s) (𝓝[≠] 1)
      (𝓝 (ordinary m (disc m) (level m) 1)) := by
  simpa only [one_mul, fieldZeta, mul_assoc] using riemannZeta_residue_one.mul
    ((h.analytic.ordinary_holo.continuous.tendsto 1).mono_left nhdsWithin_le_nhds)

theorem fieldCompleted_formula (s : ℂ) (hs : 1 < s.re) :
    fieldCompleted m s = fieldScale m s * fieldZeta m s := by
  have he := line_continues.completion s hs
  rw [line_scale] at he
  rw [fieldCompleted,he,h.analytic.arch s hs, Gammaℝ_mul_Gammaℝ_add_one,fieldScale,fieldZeta]
  ring

theorem fieldCompleted_reflection (s : ℂ) : fieldCompleted m (1-s) = fieldCompleted m s := by
  rw [fieldCompleted,fieldCompleted,h.analytic.reflection,completedRiemannZeta_one_sub]

include hlocal

theorem fieldZeta_series (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (fun n => Nat.card {I : Ideal (𝓞 (Geom.F m)) // Ideal.absNorm I = n}) s
      (fieldZeta m s) := by
  have he := (LSeriesHasSum_one hs).convolution (h.analytic.series s hs)
  refine (LSeriesHasSum_congr _ _ ?_).mp he
  intro n hn
  rw [one_convolution_apply]
  exact_mod_cast (hlocal.ideal_count n (Nat.pos_of_ne_zero hn)).symm

theorem fieldZeta_eq {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (Geom.F m) s = fieldZeta m s :=
  (h.fieldZeta_series hlocal s hs).LSeries_eq

theorem plane_special :
    ordinary m (disc m) (level m) 1 = (dedekindZeta_residue (Geom.F m) : ℂ) := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_one] using
        (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x : ℂ) ≠ 1
      exact_mod_cast (show 1 < x from hx).ne'
  apply tendsto_nhds_unique _ (tendsto_sub_one_mul_dedekindZeta_nhdsGT (Geom.F m))
  refine (h.fieldZeta_residue.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 1 < (x : ℂ).re := hx
  simp only [Function.comp_apply, h.fieldZeta_eq hlocal hx']

theorem field_continues :
    (fieldFactors m).Continues (fieldZeta m) (fieldCompleted m) := by
  refine ⟨zeta_meromorphic.mul (entire_mero h.analytic.ordinary_holo),
    completed_zeta_meromorphic.mul (entire_mero h.analytic.complete_holo),?_,
    h.fieldCompleted_formula⟩
  intro s hs
  have ht := (line_continues.product s hs).mul (h.comparison.galois_cont.product s hs)
  unfold fieldZeta
  convert ht using 1
  funext p
  let _ : Fact p.val.Prime := ⟨p.property⟩
  simp only [Factors.localValue,fieldFactors,hlocal p.val, Polynomial.map_mul,
    Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,Polynomial.eval_mul,
    galoisFactors, determinant_eq m p (determinant_spec m p).choose_spec,line_poly,
    mul_inv]

theorem cubicZeta_of_local : CubicZeta m := by
  refine ⟨hlocal,hlocal.ideal_count,h.fieldZeta_series hlocal,fun _ => h.fieldZeta_eq hlocal,
    ?_,h.field_continues hlocal,h.fieldCompleted_reflection,?_,h.plane_special hlocal,?_⟩
  · intro s hs
    rw [h.fieldZeta_eq hlocal hs,h.fieldCompleted_formula s hs]
  · rw [← h.plane_special hlocal]
    exact h.fieldZeta_residue
  rw [h.plane_special hlocal]
  exact ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero _)

end System

theorem CubicZeta.values {m : Parameter} (z : CubicZeta m) (v : (fieldFactors m).Valid) :
    (fieldFactors m).ordinary v = normal (fieldZeta m) ∧
    (fieldFactors m).completed v = normal (fieldCompleted m) :=
  (fieldFactors m).values v z.continuation

end
end Level23.Artin.CubicFamily
