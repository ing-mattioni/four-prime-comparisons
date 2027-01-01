module
public import Level23.AdelicLevel
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
open NumberField IsDedekindDomain Topology Filter Rat.HeightOneSpectrum
open scoped MatrixGroups NumberField.AdeleRing
namespace Level23.Adelic
noncomputable section

abbrev Place := HeightOneSpectrum ℤ
abbrev prime (v : Place) := (primesEquiv v).val
local instance (v : Place) : Fact (prime v).Prime := ⟨(primesEquiv v).property⟩
abbrev localRing (v : Place) := ℚ_[prime v]
abbrev pad (v : Place) := adicCompletion.padicEquiv v

def pv (v : Place) : F →+* localRing v where
  toFun x := pad v (x v)
  map_one' := (pad v).map_one
  map_mul' _ _ := (pad v).map_mul _ _
  map_zero' := (pad v).map_zero
  map_add' _ _ := (pad v).map_add _ _

@[simp] theorem pv_rat (x : ℚ) (v : Place) : pv v (qf x) = (x : localRing v) := by
  change ((pv v).comp qf) x = _
  rw [Subsingleton.elim ((pv v).comp qf) (Rat.castHom _)]
  rfl

theorem integralAt (x : F) (v : Place) :
    x v ∈ v.adicCompletionIntegers ℚ ↔ ‖pv v x‖ ≤ 1 := by
  have H := adicCompletion.padicEquiv_bijOn v
  refine ⟨fun h => H.1 h, fun h => ?_⟩
  obtain ⟨y,hy,he⟩ := H.2.2 (show pv v x ∈ PadicInt.subring (prime v) from h)
  exact (pad v).injective he ▸ hy

theorem integral_iff (x : F) : x ∈ integers ↔ ∀ v, ‖pv v x‖ ≤ 1 :=
  forall_congr' (integralAt x)

theorem eventually_int (x : F) : ∀ᶠ v in cofinite, ‖pv v x‖ ≤ 1 :=
  (FiniteAdeleRing.cofinite_mem_adicCompletionIntegers x).mono
    fun v h => (integralAt x v).mp h

theorem other_norm {w v : Place} (hne : w ≠ v) : ‖(prime v : localRing w)‖ = 1 := by
  have h : ¬prime w ∣ prime v := by
    intro he
    exact hne (primesEquiv.injective (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq (primesEquiv w).property (primesEquiv v).property).mp he)))
  apply le_antisymm
  · exact_mod_cast Padic.norm_int_le_one (p := prime w) (prime v)
  · contrapose! h
    have H := (Padic.norm_intCast_lt_one_iff (p := prime w) (k := prime v)).mp (by simpa using h)
    exact_mod_cast H

theorem local_fractional (v : Place) (x : localRing v) :
    ∃ r : ℚ, ‖x - r‖ ≤ 1 ∧ ∀ w : Place, w ≠ v → ‖(r : localRing w)‖ ≤ 1 := by
  let p := prime v
  have hp := (primesEquiv v).property
  have hp0 : (p : localRing v) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ‖x * (p : localRing v)^n‖ ≤ 1 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := prime v))).const_mul x
    rw [mul_zero] at h
    exact (h.norm.eventually (gt_mem_nhds (by simp : ‖(0 : localRing v)‖ < 1))).exists.imp
      (fun _ h => le_of_lt h)
  let a : ℤ_[prime v] := ⟨_,hn⟩
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
  refine ⟨(a.appr n : ℚ) / (p : ℚ)^n, ?_, ?_⟩
  · have he := congrArg (fun z : ℤ_[prime v] => (z : localRing v)) hy
    have he' : x * (p : localRing v)^n - (a.appr n : localRing v) =
        (p : localRing v)^n * y := by simpa [a] using! he
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_natCast]
    have h : x - (a.appr n : localRing v) / (p : localRing v)^n = y := by
      field_simp
      linear_combination he'
    rw [h]
    exact y.2
  · intro w hw
    rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_natCast,norm_div,norm_pow,
      other_norm hw,one_pow,div_one]
    exact_mod_cast Padic.norm_int_le_one (p := prime w) (a.appr n)

private theorem approx_on (S : Set Place) (hs : S.Finite) (x : F)
    (hx : ∀ v, v ∉ S → ‖pv v x‖ ≤ 1) : ∃ q : ℚ, x - qf q ∈ integers := by
  induction S, hs using Set.Finite.induction_on generalizing x with
  | empty => exact ⟨0, by simpa using (integral_iff x).mpr (fun v => hx v (by simp))⟩
  | @insert v S hv hs ih =>
    obtain ⟨r,hv',hw⟩ := local_fractional v (pv v x)
    have h : ∀ w, w ∉ S → ‖pv w (x - qf r)‖ ≤ 1 := by
      intro w hn
      rw [map_sub,pv_rat]
      by_cases he : w = v
      · subst w; exact hv'
      · rw [sub_eq_add_neg]
        exact (Padic.nonarchimedean _ _).trans (max_le (hx w (by simp [he,hn]))
          (by simpa using hw w he))
    obtain ⟨q,hq⟩ := ih _ h
    exact ⟨r+q, by rw [map_add,← sub_sub]; exact hq⟩

theorem approx (x : F) : ∃ q : ℚ, x - qf q ∈ integers := by
  exact approx_on _ (eventually_int x) x (fun v h => not_not.mp h)

theorem integer_open : IsOpen (integers : Set F) :=
  RestrictedProduct.isOpen_forall_mem
    (A := fun v : Place => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)))
    (fun _ => Valued.isOpen_valuationSubring _)

theorem tendsto_integral {x : ℕ → F} (hx : ∀ n, x n ∈ integers)
    (h : ∀ v, Tendsto (fun n => pv v (x n)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  let R (v : Place) := v.adicCompletion ℚ
  let B (v : Place) : Set (R v) := v.adicCompletionIntegers ℚ
  let y (n : ℕ) (v : Place) : B v := ⟨x n v,hx n v⟩
  let z (v : Place) : B v := ⟨0, (v.adicCompletionIntegers ℚ).zero_mem⟩
  have H : Tendsto y atTop (𝓝 z) := by
    refine tendsto_pi_nhds.mpr fun v => tendsto_subtype_rng.mpr ?_
    have he := ((pad v).symm.continuous.tendsto 0).comp (h v)
    change Tendsto (fun n => (pad v).symm ((pad v) (x n v))) atTop (𝓝 ((pad v).symm 0)) at he
    simpa only [ContinuousAlgEquiv.symm_apply_apply, map_zero] using! he
  exact (RestrictedProduct.isEmbedding_structureMap (R := R) (A := B) (𝓕 := cofinite)
    |>.continuous.tendsto z).comp H

theorem factorial_small (v : Place) :
    Tendsto (fun n : ℕ => ‖(n.factorial : localRing v)‖) atTop (𝓝 0) := by
  refine (tendsto_order.2 ⟨?_,?_⟩)
  · exact fun b hb => Eventually.of_forall fun n => hb.trans_le (norm_nonneg _)
  intro b hb
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (Padic.norm_p_lt_one (p := prime v))).norm
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (by simpa using hb : ‖(0 : localRing v)‖ < b))).exists
  filter_upwards [eventually_ge_atTop (prime v ^ k)] with n hn
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (pow_pos (primesEquiv v).property.pos k) hn
  rw [hm,Nat.cast_mul,Nat.cast_pow,norm_mul]
  have h : ‖(m : localRing v)‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one (p := prime v) m
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h) hk

theorem rational_sequence (x : F) : ∃ q : ℕ → ℚ, Tendsto (fun n => qf (q n)) atTop (𝓝 x) := by
  choose r hr using fun n : ℕ => approx (qf (n.factorial : ℚ)⁻¹ * x)
  let q (n : ℕ) := (n.factorial : ℚ) * r n
  let y (n : ℕ) := x - qf (q n)
  have he (n : ℕ) : y n = (n.factorial : F) * (qf (n.factorial : ℚ)⁻¹ * x - qf (r n)) := by
    have hn : (n.factorial : ℚ) ≠ 0 := by positivity
    unfold y q
    rw [mul_sub,← mul_assoc, ← map_natCast qf, ← map_mul, mul_inv_cancel₀ hn,
      map_one,one_mul,map_mul]
  have hy : Tendsto y atTop (𝓝 0) := by
    refine tendsto_integral (fun n => by rw [he]; exact integers.mul_mem (natCast_mem _ _) (hr n)) ?_
    intro v
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) ?_ (factorial_small v)
    intro n
    rw [he,map_mul,map_natCast,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((integral_iff _).mp (hr n) v)
  have h := (tendsto_const_nhds (x := x)).sub hy
  exact ⟨q, by simpa [y] using h⟩

end
end Level23.Adelic
