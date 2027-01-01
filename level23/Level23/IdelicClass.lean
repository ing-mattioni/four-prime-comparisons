module
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.Topology.Algebra.Group.Units

/-!
# The ideal-class map for the ideles of a number field

A local uniformizer maps to the class of its prime. The sign of the
additive valuation is the opposite of the logarithm of Mathlib's
multiplicative valuation. No reciprocity theorem is used here.
-/
@[expose] public section
open IsDedekindDomain NumberField HeightOneSpectrum
open scoped nonZeroDivisors AdeleRing Classical
namespace Level23.Idelic
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

abbrev Place := HeightOneSpectrum (𝓞 K)
abbrev Ideles := IdeleGroup (𝓞 K) K
abbrev C := IdeleClassGroup (𝓞 K) K
abbrev Fractionals := FractionalIdeal (𝓞 K)⁰ K

def prime (v : Place K) : (Ideal (𝓞 K))⁰ :=
  ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

def ord (x : Ideles K) (v : Place K) : ℤ :=
  -WithZero.log (Valued.v (x.val.2 v))

theorem ne_zero (x : Ideles K) (v : Place K) : x.val.2 v ≠ 0 :=
  (AdeleRing.isUnit_iff.mp x.isUnit).2.1 v

theorem finite_ord (x : Ideles K) :
    ∀ᶠ v in Filter.cofinite, ord K x v = 0 := by
  filter_upwards [(AdeleRing.isUnit_iff.mp x.isUnit).2.2] with v hv
  simp [ord, hv]

theorem ord_one (v : Place K) : ord K 1 v = 0 := by
  change -WithZero.log (Valued.v (1 : v.adicCompletion K)) = 0
  simp

theorem ord_mul (x y : Ideles K) (v : Place K) :
    ord K (x*y) v = ord K x v + ord K y v := by
  change -WithZero.log (Valued.v (x.val.2 v * y.val.2 v)) = _
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr (ne_zero K x v))
    ((Valuation.ne_zero_iff _).mpr (ne_zero K y v))]
  simp [ord, add_comm]

theorem frac_ext {I J : (Fractionals K)ˣ}
    (h : ∀ v : Place K, FractionalIdeal.count K v I.val = FractionalIdeal.count K v J.val) :
    I = J := by
  apply Units.ext
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K I.ne_zero,
      ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K J.ne_zero]
  simp_rw [h]

def idealOf (x : Ideles K) : (Fractionals K)ˣ :=
  Units.mk0 (∏ᶠ v : Place K, (v.asIdeal : Fractionals K) ^ ord K x v)
    (finprod_ne_zero fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot))

theorem count_idealOf (x : Ideles K) (v : Place K) :
    FractionalIdeal.count K v (idealOf K x).val = ord K x v :=
  FractionalIdeal.count_finprod K v (ord K x) (finite_ord K x)

def toIdeal : Ideles K →* (Fractionals K)ˣ where
  toFun := idealOf K
  map_one' := by
    apply frac_ext
    intro v
    rw [count_idealOf, ord_one, Units.val_one, FractionalIdeal.count_one]
  map_mul' x y := by
    apply frac_ext
    intro v
    rw [count_idealOf, ord_mul, Units.val_mul,
      FractionalIdeal.count_mul K v (idealOf K x).ne_zero (idealOf K y).ne_zero,
      count_idealOf, count_idealOf]

theorem count_toIdeal (x : Ideles K) (v : Place K) :
    FractionalIdeal.count K v (toIdeal K x).val = ord K x v :=
  count_idealOf K x v

def toClass : Ideles K →* ClassGroup (𝓞 K) :=
  (ClassGroup.mk K).comp (toIdeal K)

theorem toIdeal_surjective : Function.Surjective (toIdeal K) := by
  intro I
  choose f hf using fun v : Place K =>
    valuedAdicCompletion_surjective K v (WithZero.exp (-FractionalIdeal.count K v I.val))
  have hone : ∀ᶠ v in Filter.cofinite, Valued.v (f v) = 1 := by
    filter_upwards [FractionalIdeal.finite_factors I.val] with v hv
    simp [hf, hv]
  let a : 𝔸[K] := (1, ⟨f, by
    filter_upwards [hone] with v hv
    exact (mem_adicCompletionIntegers _ K v).mpr hv.le⟩)
  have ha : IsUnit a := by
    refine AdeleRing.isUnit_iff.mpr ⟨fun _ => one_ne_zero, fun v => ?_, hone⟩
    exact (Valuation.ne_zero_iff _).mp ((hf v).trans_ne WithZero.exp_ne_zero)
  refine ⟨ha.unit, frac_ext K ?_⟩
  intro v
  rw [count_toIdeal]
  change -WithZero.log (Valued.v (f v)) = _
  rw [hf, WithZero.log_exp, neg_neg]

theorem toClass_surjective : Function.Surjective (toClass K) := by
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨x, hx⟩ := toIdeal_surjective K (FractionalIdeal.mk0 K I)
  exact ⟨x, by rw [toClass, MonoidHom.comp_apply, hx, ClassGroup.mk_mk0]⟩

theorem count_principal (v : Place K) {x : K} (hx : x ≠ 0) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) =
      -WithZero.log (v.valuation K x) := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hx
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have haI : Ideal.span {a} ≠ (0 : Ideal (𝓞 K)) := Ideal.span_singleton_eq_bot.not.mpr ha
  have hbI : Ideal.span {b} ≠ (0 : Ideal (𝓞 K)) := Ideal.span_singleton_eq_bot.not.mpr hb'
  rw [← FractionalIdeal.spanSingleton_div_spanSingleton K,
    ← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_span_singleton,
    div_eq_mul_inv, FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr haI)
      (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hbI)),
    FractionalIdeal.count_inv, FractionalIdeal.count_coe K v haI, FractionalIdeal.count_coe K v hbI,
    map_div₀, valuation_of_algebraMap, valuation_of_algebraMap,
    WithZero.log_div (v.intValuation_ne_zero _ ha) (v.intValuation_ne_zero _ hb'),
    intValuation_if_neg _ ha, intValuation_if_neg _ hb', WithZero.log_exp, WithZero.log_exp]
  abel

theorem toIdeal_principal (x : Kˣ) :
    (toIdeal K (IdeleGroup.unitEmbedding (𝓞 K) K x)).val =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val := by
  let J := Units.mk0 _ (FractionalIdeal.spanSingleton_ne_zero_iff (S := (𝓞 K)⁰) |>.mpr x.ne_zero)
  suffices toIdeal K (IdeleGroup.unitEmbedding (𝓞 K) K x) = J by rw [this]; rfl
  apply frac_ext
  intro v
  rw [count_toIdeal, ord]
  change -WithZero.log (Valued.v (↑x.val : v.adicCompletion K)) =
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val)
  rw [adicCompletion.valued_coe, count_principal K v x.ne_zero]

theorem toClass_principal (x : Kˣ) :
    toClass K (IdeleGroup.unitEmbedding (𝓞 K) K x) = 1 := by
  rw [toClass, MonoidHom.comp_apply, ClassGroup.mk_eq_one_iff]
  exact ⟨⟨x.val, by rw [toIdeal_principal, FractionalIdeal.coe_spanSingleton]⟩⟩

def classMap : C K →* ClassGroup (𝓞 K) :=
  QuotientGroup.lift (IdeleGroup.principalSubgroup (𝓞 K) K) (toClass K) (by
    rintro _ ⟨x,rfl⟩
    exact toClass_principal K x)

theorem classMap_mk (x : Ideles K) :
    classMap K (QuotientGroup.mk x) = toClass K x := rfl

theorem classMap_surjective : Function.Surjective (classMap K) := by
  intro c
  obtain ⟨x,rfl⟩ := toClass_surjective K c
  exact ⟨QuotientGroup.mk x, rfl⟩

theorem toIdeal_units (x : Ideles K) (h : ∀ v : Place K, Valued.v (x.val.2 v) = 1) :
    toIdeal K x = 1 := by
  apply frac_ext
  intro v
  rw [count_toIdeal, ord, h, Units.val_one, FractionalIdeal.count_one, WithZero.log_one, neg_zero]

theorem toClass_units (x : Ideles K) (h : ∀ v : Place K, Valued.v (x.val.2 v) = 1) :
    toClass K x = 1 := by
  rw [toClass, MonoidHom.comp_apply, toIdeal_units K x h, map_one]

theorem toClass_infinite (v : InfinitePlace K) (x : v.Completionˣ) :
    toClass K (IdeleGroup.ofCompletion (𝓞 K) K v x) = 1 := by
  apply toClass_units
  intro w
  exact Valuation.map_one _

theorem toIdeal_local (v : Place K) (x : (v.adicCompletion K)ˣ) :
    toIdeal K (IdeleGroup.ofAdicCompletion (𝓞 K) K v x) =
      FractionalIdeal.mk0 K (prime K v) ^ (-WithZero.log (Valued.v x.val)) := by
  apply frac_ext
  intro w
  rw [count_toIdeal, ord, Units.val_zpow_eq_zpow_val, FractionalIdeal.coe_mk0,
    FractionalIdeal.count_zpow, prime, FractionalIdeal.count_maximal]
  change -WithZero.log (Valued.v (RestrictedProduct.mulSingle
    (fun z : Place K => z.adicCompletionIntegers K) v x.val w)) = _
  by_cases h : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same, ite_eq_left rfl, mul_one]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h, map_one, WithZero.log_one, neg_zero,
      ite_eq_right (Ne.symm h), mul_zero]

theorem toClass_local (v : Place K) (x : (v.adicCompletion K)ˣ) :
    toClass K (IdeleGroup.ofAdicCompletion (𝓞 K) K v x) =
      ClassGroup.mk0 (prime K v) ^ (-WithZero.log (Valued.v x.val)) := by
  rw [toClass, MonoidHom.comp_apply, toIdeal_local, map_zpow, ClassGroup.mk_mk0]

theorem classMap_infinite (v : InfinitePlace K) (x : v.Completionˣ) :
    classMap K (IdeleClassGroup.ofCompletion (𝓞 K) K v x) = 1 :=
  toClass_infinite K v x

theorem classMap_local (v : Place K) (x : (v.adicCompletion K)ˣ) :
    classMap K (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) =
      ClassGroup.mk0 (prime K v) ^ (-WithZero.log (Valued.v x.val)) :=
  toClass_local K v x

theorem exists_uniformizer (v : Place K) :
    ∃ x : (v.adicCompletion K)ˣ, Valued.v x.val = WithZero.exp (-1 : ℤ) := by
  obtain ⟨x,hx⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (-1 : ℤ))
  exact ⟨Units.mk0 x ((Valuation.ne_zero_iff _).mp (hx.trans_ne WithZero.exp_ne_zero)), hx⟩

theorem classMap_uniformizer (v : Place K) (x : (v.adicCompletion K)ˣ)
    (hx : Valued.v x.val = WithZero.exp (-1 : ℤ)) :
    classMap K (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) =
      ClassGroup.mk0 (prime K v) := by
  rw [classMap_local, hx, WithZero.log_exp, neg_neg, zpow_one]

open scoped Topology

theorem locallyConstant_toIdeal : IsLocallyConstant (toIdeal K) := by
  let U := {a : 𝔸ᶠ[K] | ∀ v : Place K, a v ∈ v.adicCompletionIntegers K}
  have hu : IsOpen U := RestrictedProduct.isOpen_forall_mem
    (A := fun v : Place K => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (fun v => Valued.isOpen_valuationSubring _)
  have he : ∀ᶠ x : Ideles K in 𝓝 1, x.val.2 ∈ U := by
    have hc : Continuous (fun x : Ideles K => x.val.2) := continuous_snd.comp Units.continuous_val
    exact (hu.preimage hc).mem_nhds (fun _ => one_mem _)
  have hi : ∀ᶠ x : Ideles K in 𝓝 1, toIdeal K x = 1 := by
    have hinv : Filter.Tendsto (fun x : Ideles K => x⁻¹) (𝓝 1) (𝓝 1) := by
      simpa only [inv_one] using (continuous_inv.tendsto (1 : Ideles K))
    filter_upwards [he, hinv.eventually he] with x hx hx'
    apply toIdeal_units
    intro v
    have h₁ := (mem_adicCompletionIntegers _ K v).mp (hx v)
    have h₂ := (mem_adicCompletionIntegers _ K v).mp (hx' v)
    have hm : x.val.2 v * (x⁻¹).val.2 v = 1 := congrArg (fun y : 𝔸[K] => y.2 v) x.val_inv
    refine le_antisymm h₁ ?_
    calc
      1 = Valued.v (x.val.2 v) * Valued.v ((x⁻¹).val.2 v) := by rw [← map_mul, hm, map_one]
      _ ≤ Valued.v (x.val.2 v) := mul_le_of_le_one_right zero_le h₂
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Filter.Tendsto (fun y : Ideles K => y * x⁻¹) (𝓝 x) (𝓝 1) := by
    simpa [Pi.mul_def] using (continuous_id.mul (continuous_const (y := x⁻¹))).tendsto x
  filter_upwards [hc.eventually hi] with y hy
  simpa only [map_mul, map_inv, mul_inv_eq_one] using hy

theorem locallyConstant_toClass : IsLocallyConstant (toClass K) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (locallyConstant_toIdeal K) x] with y hy
  exact congrArg (ClassGroup.mk K) hy

theorem continuous_toClass {M : Type*} [Monoid M] [TopologicalSpace M]
    (χ : ClassGroup (𝓞 K) →* M) : Continuous (χ.comp (toClass K)) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (locallyConstant_toClass K) x] with y hy
  exact congrArg χ hy

theorem continuous_classMap {M : Type*} [Monoid M] [TopologicalSpace M]
    (χ : ClassGroup (𝓞 K) →* M) : Continuous (χ.comp (classMap K)) := by
  apply (QuotientGroup.isQuotientMap_mk (IdeleGroup.principalSubgroup (𝓞 K) K)).continuous_iff.mpr
  exact continuous_toClass K χ

end
end Level23.Idelic
