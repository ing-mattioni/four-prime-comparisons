module
public import Level23.SplZetaQuadratic
public import Level23.SplZetaGlobal

/-! Dirichlet's quadratic factorization from ideal counts in the
resolvent, including the primitive quadratic L-value at one. -/
@[expose] public section
open NumberField NumberField.InfinitePlace Complex Filter Topology
open Level23.Reciprocity
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section

variable (m : Parameter)

open Polynomial in
theorem quadratic_complex_factor (p : ℕ) [Fact p.Prime] :
    (∏ I ∈ IdealSieve.above (E m) p, (1 - X ^ I.inertiaDeg ℤ : ℤ[X])).map
      (Int.castRingHom ℂ) = (1-X)*(1-C (nebentypus (disc m) p)*X) := by
  obtain ⟨a,he,_⟩ := normalized_discr m
  rw [quadratic_ideal_factor,nebentypus_prime m he p]
  simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_C,
    Polynomial.map_X,Int.coe_castRingHom]

open PowerSeries in
theorem quadratic_inverse (p : ℕ) [Fact p.Prime] :
    expansion (constantSequence * characterSequence m) p *
    (∏ I ∈ IdealSieve.above (E m) p, (1 - X ^ I.inertiaDeg ℤ : PowerSeries ℂ)) = 1 := by
  have hd := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) (quadratic_complex_factor m p)
  rw [Polynomial.map_prod,map_prod] at hd
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X,Polynomial.coe_sub,Polynomial.coe_one,
    Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_pow] at hd
  rw [hd,expand_mul,mul_mul_mul_comm,expand_constant,expand_character,one_mul]

theorem quadratic_multiplicative :
    (constantSequence * characterSequence m).IsMultiplicative := by
  have hc : constantSequence.IsMultiplicative :=
    lifted_multiplicative 1 rfl (fun _ _ _ => (one_mul 1).symm)
  refine hc.mul ?_
  apply lifted_multiplicative
  · simp
  intro a b _
  rw [Nat.cast_mul,map_mul]

theorem quadratic_count (n : ℕ) (hn : 0 < n) :
    (Nat.card {I : Ideal (𝓞 (E m)) // Ideal.absNorm I = n} : ℂ) =
      ∑ d ∈ n.divisors, nebentypus (disc m) d := by
  rw [count_by_expansion (E m) _ (quadratic_inverse m) (quadratic_multiplicative m) n hn]
  exact one_convolution_apply (fun d : ℕ => nebentypus (disc m) d) n

theorem quadratic_series {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => Nat.card {I : Ideal (𝓞 (E m)) // Ideal.absNorm I = n}) s
      (riemannZeta s * signL m s) := by
  let : NeZero (disc m).natAbs := ⟨(level_pos m).ne'⟩
  have hχ := ((nebentypus (disc m)).LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  rw [signL,DirichletCharacter.LFunction_eq_LSeries _ hs]
  refine (LSeriesHasSum_congr _ _ ?_).mp ((LSeriesHasSum_one hs).convolution hχ)
  intro n hn
  rw [one_convolution_apply,quadratic_count m n (Nat.pos_of_ne_zero hn)]

theorem quadratic_dedekind {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (E m) s = riemannZeta s * signL m s :=
  (quadratic_series m hs).LSeries_eq

theorem quadratic_signature :
    nrRealPlaces (E m) = 0 ∧ nrComplexPlaces (E m) = 1 := by
  let _ := imaginary m
  have he := IsTotallyComplex.finrank (E m)
  rw [quadratic] at he
  exact ⟨IsTotallyComplex.nrRealPlaces_eq_zero _,by omega⟩

theorem quadratic_scale (s : ℂ) :
    dedekindScale (E m) s = (↑(Real.sqrt (level m)) : ℂ) ^ s * Gammaℂ s := by
  rw [dedekindScale,(quadratic_signature m).1,(quadratic_signature m).2,pow_zero,one_mul,pow_one]
  rw [← Geom.normalize_level]
  rfl

open Polynomial in
def quadraticFactors : Factors where
  poly p := (∏ I ∈ IdealSieve.above (E m) p.val,
    (1 - X ^ I.inertiaDeg ℤ : ℤ[X])).map (Int.castRingHom ℂ)
  scale := dedekindScale (E m)

theorem quadratic_continues :
    (quadraticFactors m).Continues (riemannZeta * signL m)
      (completedRiemannZeta * signCompleted m) := by
  have hz := line_continues
  have hχ := sign_continues m
  refine ⟨hz.ordinary.mul hχ.ordinary,hz.completed.mul hχ.completed,?_,?_⟩
  · intro s hs
    rw [Pi.mul_apply]
    convert (hz.product s hs).mul (hχ.product s hs) using 1
    funext p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    simp only [Factors.localValue,quadraticFactors,signFactors,line_poly,quadratic_complex_factor,
      Polynomial.eval_mul,mul_inv]
  intro s hs
  rw [Pi.mul_apply,Pi.mul_apply,hz.completion s hs,hχ.completion s hs,line_scale]
  simp only [quadraticFactors,signFactors,quadratic_scale]
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  ring

theorem quadratic_reflection (s : ℂ) :
    (completedRiemannZeta * signCompleted m) (1-s) =
      (completedRiemannZeta * signCompleted m) s := by
  rw [Pi.mul_apply,Pi.mul_apply,sign_reflection,completedRiemannZeta_one_sub]

theorem special_from_ideals {K : Type} [Field K] [NumberField K]
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (he : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * f s) :
    f 1 = (dedekindZeta_residue K : ℂ) := by
  have hz : Tendsto (fun s : ℂ => (s-1) * (riemannZeta s * f s)) (𝓝[≠] 1) (𝓝 (f 1)) := by
    simpa only [one_mul,mul_assoc] using riemannZeta_residue_one.mul
      ((hf.continuous.tendsto 1).mono_left nhdsWithin_le_nhds)
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_one] using
        (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x : ℂ) ≠ 1
      exact_mod_cast (show 1 < x from hx).ne'
  apply tendsto_nhds_unique _ (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  refine (hz.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 1 < (x : ℂ).re := hx
  simp only [Function.comp_apply,he _ hx']

theorem sign_residue : signL m 1 = (dedekindZeta_residue (E m) : ℂ) :=
  special_from_ideals _ (sign_entire m).1 (fun _ => quadratic_dedekind m)

theorem sign_positive : 0 < (signL m 1).re := by
  rw [sign_residue,ofReal_re]
  exact dedekindZeta_residue_pos _

end
end Level23.Artin.CubicFamily.Split
