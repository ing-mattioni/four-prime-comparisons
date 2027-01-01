module
public import Level23.FamAdeleOmega

/-! Local formulas for the finite components of the central character. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Matrix.GeneralLinearGroup
open scoped Classical
namespace Level23.Adelic.LevelN
noncomputable section
local instance (v : Place) : Fact (prime v).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable {N : ℕ} [NeZero N] {f : Form N} {χ : DirichletCharacter ℂ N}
variable (hf : f ≠ 0) (hχ : HasCharacter f χ)

theorem central_finite (u : Aˣ) (hu : ∀ w, ‖pv w (finiteUnit u).val‖ = 1)
    (ha : 0 < (realUnit u).val) (d : ℤ)
    (hd : ∀ v, prime v ∣ N →
      ‖(d : localRing v) * pv v (finiteUnit u).val - 1‖ ≤ ‖(N : localRing v)‖) :
    central hf hχ u = χ d := by
  have H : deep N ((d : F) * (finiteUnit u).val - 1) := by
    rw [deep_iff,integral_iff]
    intro w
    rw [map_mul, pv_rat, Rat.cast_inv, Rat.cast_natCast, norm_mul,norm_inv,
      map_sub,map_mul,map_intCast,map_one]
    by_cases hw : prime w ∣ N
    · apply (inv_mul_le_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N) :
        (N : localRing w) ≠ 0))).mpr
      simpa only [mul_one] using hd w hw
    · have hN : ‖(N : localRing w)‖ = 1 :=
        Padic.norm_natCast_eq_one_iff.mpr
          ((Rat.HeightOneSpectrum.primesEquiv w).property.coprime_iff_not_dvd.mpr hw)
      rw [hN,inv_one,one_mul,sub_eq_add_neg]
      apply (Padic.nonarchimedean _ _).trans
      rw [norm_neg,norm_one,norm_mul,hu,mul_one]
      exact max_le (Padic.norm_int_le_one _) le_rfl
  rw [central_explicit hf hχ u hu d H,abs_of_pos ha,div_self (by exact_mod_cast ha.ne'),mul_one]

theorem omega_units (v : Place) (r : (v.adicCompletion ℚ)ˣ)
    (hr : ‖pad v r.val‖ = 1) (d : ℤ)
    (hd : prime v ∣ N → ‖(d : localRing v) * pad v r.val - 1‖ ≤ ‖(N : localRing v)‖)
    (hd' : ∀ w, w ≠ v → prime w ∣ N → ‖(d : localRing w) - 1‖ ≤ ‖(N : localRing w)‖) :
    omega hf hχ (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) = χ d := by
  refine central_finite hf hχ (asIdele v r) ?_ ?_ d ?_
  · intro w
    by_cases hw : w = v
    · subst w; rw [pv_single_self]; exact hr
    · rw [pv_single_ne hw,norm_one]
  · rw [real_asIdele]; exact one_pos
  · intro w hw
    by_cases h : w = v
    · subst w; rw [pv_single_self]; exact hd hw
    · rw [pv_single_ne h,mul_one]; exact hd' w h hw

theorem omega_congruence (v : Place) (r : (v.adicCompletion ℚ)ˣ)
    (hr : ‖pad v r.val‖ = 1)
    (hd : prime v ∣ N → ‖pad v r.val - 1‖ ≤ ‖(N : localRing v)‖) :
    omega hf hχ (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) = 1 := by
  rw [omega_units hf hχ v r hr 1 (by simpa using hd)
    (by intro w _ _; simp),Int.cast_one,map_one]

theorem omega_unramified {v : Place} (hv : ¬ prime v ∣ N) (r : (v.adicCompletion ℚ)ˣ)
    (hr : ‖pad v r.val‖ = 1) :
    omega hf hχ (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) = 1 :=
  omega_congruence hf hχ v r hr (fun h => (hv h).elim)

/-- The uniformizer value with an explicit CRT representative, including ramified places. -/
theorem omega_prime_residue (v : Place) (d : ℤ)
    (hd : prime v ∣ N → ‖(d : localRing v) - 1‖ ≤ ‖(N : localRing v)‖)
    (hd' : ∀ w, w ≠ v → prime w ∣ N →
      ‖(d : localRing w) - (prime v : localRing w)‖ ≤ ‖(N : localRing w)‖) :
    omega hf hχ (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (localPrime v)) = χ d := by
  let r := Units.mk0 (prime v : ℚ) (Nat.cast_ne_zero.mpr
    (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero)
  let a := asIdele v (localPrime v)
  let u := principalUnit r⁻¹ * a
  have hp : 0 < (prime v : ℝ) := by exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv v).property.pos
  have hu : 0 < (realUnit u).val := by
    rw [show (realUnit u).val = archRing (algebraMap ℚ A (r⁻¹).val) * (realUnit a).val from map_mul archRing _ _,
      show archRing (algebraMap ℚ A (r⁻¹).val) = ((r⁻¹).val : ℝ) by
        change (archRing.comp (algebraMap ℚ A)) _ = _
        rw [Subsingleton.elim (archRing.comp (algebraMap ℚ A)) (Rat.castHom ℝ)]
        rfl,show (realUnit a).val = 1 from real_asIdele _ _,mul_one]
    change 0 < (((prime v : ℚ)⁻¹ : ℚ) : ℝ)
    push_cast; positivity
  have he (w : Place) : pv w (finiteUnit u).val =
      (prime v : localRing w)⁻¹ * pv w (finiteUnit a).val := by
    change pv w (qf ((prime v : ℚ)⁻¹) * (finiteUnit a).val) = _
    rw [map_mul,pv_rat,Rat.cast_inv,Rat.cast_natCast]
  have hv : pv v (finiteUnit u).val = 1 := by
    rw [he,pv_single_self]
    change (prime v : localRing v)⁻¹ * pad v (prime v : v.adicCompletion ℚ) = 1
    rw [map_natCast,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero)]
  have hw (w : Place) (hne : w ≠ v) : pv w (finiteUnit u).val = (prime v : localRing w)⁻¹ := by
    rw [he,pv_single_ne hne,mul_one]
  have h (w : Place) : ‖pv w (finiteUnit u).val‖ = 1 := by
    by_cases H : w = v
    · subst w; rw [hv,norm_one]
    · rw [hw w H,norm_inv,other_norm H,inv_one]
  have hc : central hf hχ u = central hf hχ a := by unfold u; rw [map_mul,central_principal,one_mul]
  change central hf hχ a = _
  rw [← hc]

  apply central_finite hf hχ u h hu
  intro w hw'
  by_cases he' : w = v
  · subst w; rw [hv,mul_one]; exact hd hw'
  · rw [hw w he',← div_eq_mul_inv,div_sub_one (Nat.cast_ne_zero.mpr
      (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero),norm_div,other_norm he',div_one]
    exact hd' w he' hw'

theorem omega_prime (v : Place) (hv : ¬ prime v ∣ N) :
    omega hf hχ (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (localPrime v)) = χ (prime v) := by
  rw [omega_prime_residue hf hχ v (prime v) (fun h => (hv h).elim)
    (by intro w _ _; simp),Int.cast_natCast]

end
end Level23.Adelic.LevelN
