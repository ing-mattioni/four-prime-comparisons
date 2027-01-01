module
public import Level23.AdelicCenter
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! The central character on the idele class group of ℚ. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Matrix.GeneralLinearGroup
open OMA.P_mo_398280_R1_H4
open scoped Classical
namespace Level23.Adelic
noncomputable section
local instance (v : Place) : Fact (prime v).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

def omega : IdeleClassGroup ℤ ℚ →ₜ* ℂ where
  toMonoidHom := QuotientGroup.lift (IdeleGroup.principalSubgroup ℤ ℚ) central
    (by rintro _ ⟨r,rfl⟩; exact central_principal r)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr central_continuous

theorem omega_action (u : Aˣ) (x : G A) :
    lift (x * scalar2 u) = omega (QuotientGroup.mk u) * lift x := central_action u x

theorem omega_square (x : IdeleClassGroup ℤ ℚ) : omega x ^ 2 = 1 :=
  QuotientGroup.induction_on x central_square

theorem omega_unitary (x : IdeleClassGroup ℤ ℚ) : ‖omega x‖ = 1 := by
  rcases sq_eq_one_iff.mp (omega_square x) with h|h <;> simp [h]

theorem arch_sign (u : Aˣ) (hf : finiteUnit u = 1) :
    central u = (|(realUnit u).val| : ℝ) / ((realUnit u).val : ℂ) := by
  rw [central_explicit u (by simp [hf]) 1 (by simpa [hf] using deep_zero),Int.cast_one,
    map_one,one_mul]

theorem omega_infinite (r : infinity.Completionˣ) :
    omega (IdeleClassGroup.ofCompletion ℤ ℚ infinity r) =
    ((|(realUnit (IdeleGroup.ofCompletion ℤ ℚ infinity r)).val| : ℝ) /
      ((realUnit (IdeleGroup.ofCompletion ℤ ℚ infinity r)).val : ℂ)) :=
  arch_sign _ (Units.ext rfl)

theorem omega_minus_one : omega (IdeleClassGroup.ofCompletion ℤ ℚ infinity (-1)) = -1 := by
  rw [omega_infinite]
  have he : (realUnit (IdeleGroup.ofCompletion ℤ ℚ infinity (-1))).val = -1 := by
    change (InfinitePlace.Completion.ringEquivRealOfIsReal
      (IsTotallyReal.isReal infinity)) (InfiniteAdeleRing.ofCompletion infinity (-1) infinity) = -1
    have H : InfiniteAdeleRing.ofCompletion infinity (-1) infinity = -1 := by
      let _ := _root_.Classical.decEq (InfinitePlace ℚ)
      exact Pi.mulSingle_eq_same _ _
    rw [H,map_neg,map_one]
  rw [he]; norm_num

def place23 : Place := Rat.HeightOneSpectrum.primesEquiv.symm ⟨23,by decide⟩

theorem prime23 : prime place23 = 23 := by
  exact congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply ⟨23,by decide⟩)

theorem central_finite (u : Aˣ) (hu : ∀ w, ‖pv w (finiteUnit u).val‖ = 1)
    (ha : 0 < (realUnit u).val) (d : ℤ)
    (hd : ‖(d : localRing place23) * pv place23 (finiteUnit u).val - 1‖ ≤
      ‖(23 : localRing place23)‖) : central u = Classical.character d := by
  have H : deep ((d : F) * (finiteUnit u).val - 1) := by
    rw [deep_iff,integral_iff]
    intro w
    rw [map_mul, pv_rat, Rat.cast_inv, Rat.cast_ofNat, norm_mul,norm_inv,
      map_sub,map_mul,map_intCast,map_one]
    by_cases hw : w = place23
    · subst w
      apply (inv_mul_le_iff₀ (norm_pos_iff.mpr (by norm_num : (23 : localRing place23) ≠ 0))).mpr
      simpa using hd
    · have h23 : ‖(23 : localRing w)‖ = 1 := by
        simpa [prime23] using other_norm hw
      rw [h23,inv_one,one_mul,sub_eq_add_neg]
      apply (Padic.nonarchimedean _ _).trans
      rw [norm_neg,norm_one,norm_mul,hu,mul_one]
      exact max_le (Padic.norm_int_le_one _) le_rfl
  rw [central_explicit u hu d H,abs_of_pos ha,div_self (by exact_mod_cast ha.ne'),mul_one]

def asIdele (v : Place) (r : (v.adicCompletion ℚ)ˣ) : Aˣ :=
  IdeleGroup.ofAdicCompletion ℤ ℚ v r

theorem real_asIdele (v : Place) (r : (v.adicCompletion ℚ)ˣ) : (realUnit (asIdele v r)).val = 1 :=
  map_one (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal infinity))

theorem pv_single_self (v : Place) (r : (v.adicCompletion ℚ)ˣ) :
    pv v (finiteUnit (asIdele v r)).val = pad v r.val := by
  change pad v (RestrictedProduct.mulSingle (fun w : Place => w.adicCompletionIntegers ℚ)
    v r.val v) = _
  rw [RestrictedProduct.mulSingle_eq_same]

theorem pv_single_ne {v w : Place} (h : w ≠ v) (r : (v.adicCompletion ℚ)ˣ) :
    pv w (finiteUnit (asIdele v r)).val = 1 := by
  change pad w (RestrictedProduct.mulSingle (fun u : Place => u.adicCompletionIntegers ℚ)
    v r.val w) = _
  rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h,map_one]

theorem omega_unramified {v : Place} (hv : v ≠ place23) (r : (v.adicCompletion ℚ)ˣ)
    (hr : ‖pad v r.val‖ = 1) :
    omega (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) = 1 := by
  change central (asIdele v r) = 1
  have h (w : Place) : ‖pv w (finiteUnit (asIdele v r)).val‖ = 1 := by
    by_cases H : w = v
    · subst w; rw [pv_single_self,hr]
    · rw [pv_single_ne H,norm_one]
  rw [central_finite _ h (by rw [real_asIdele]; exact one_pos) 1
    (by rw [pv_single_ne (Ne.symm hv)]; simp),Int.cast_one,map_one]

def localPrime (v : Place) : (v.adicCompletion ℚ)ˣ :=
  Units.mk0 (prime v : v.adicCompletion ℚ)
    (by
      intro he
      have hh := congrArg (pad v) he
      rw [map_natCast,map_zero] at hh
      exact Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero hh)

theorem omega_prime (v : Place) :
    omega (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (localPrime v)) =
    if v = place23 then 1 else Classical.character (prime v) := by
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
  have hc : central u = central a := by unfold u; rw [map_mul,central_principal,one_mul]
  change central a = _
  rw [← hc]
  split
  · rename_i h23
    subst v
    rw [central_finite _ h hu 1 (by rw [hv]; simp),Int.cast_one,map_one]
  · rename_i h23
    rw [central_finite _ h hu (prime v : ℤ) ?_,Int.cast_natCast]
    rw [hw _ (Ne.symm h23),Int.cast_natCast,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
      (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero)]
    simp

theorem omega_ramified_units (r : (place23.adicCompletion ℚ)ˣ)
    (hr : ‖pad place23 r.val‖ = 1) (d : ℤ)
    (hd : ‖(d : localRing place23) * pad place23 r.val - 1‖ ≤ ‖(23 : localRing place23)‖) :
    omega (IdeleClassGroup.ofAdicCompletion ℤ ℚ place23 r) = Classical.character d := by
  refine central_finite (asIdele place23 r) ?_ ?_ d ?_
  · intro w
    by_cases hw : w = place23
    · subst w; rw [pv_single_self]; exact hr
    · rw [pv_single_ne hw,norm_one]
  · rw [real_asIdele]; exact one_pos
  · rw [pv_single_self]; exact hd

theorem omega_congruence (r : (place23.adicCompletion ℚ)ˣ)
    (hr : ‖pad place23 r.val‖ = 1)
    (hd : ‖pad place23 r.val - 1‖ ≤ ‖(23 : localRing place23)‖) :
    omega (IdeleClassGroup.ofAdicCompletion ℤ ℚ place23 r) = 1 := by
  rw [omega_ramified_units r hr 1 (by simpa using hd),Int.cast_one,map_one]

theorem omega_ramified :
    omega (IdeleClassGroup.ofAdicCompletion ℤ ℚ place23 (-1)) = -1 := by
  rw [omega_ramified_units _ (by simp) (-1) (by simp), Int.cast_neg,Int.cast_one]
  exact chi23_neg_one

theorem omega_order : orderOf omega = 2 := by
  have H : omega ^ 2 = 1 := by
    ext x
    exact omega_square x
  have hn : omega ≠ 1 := by
    intro he
    have H' := omega_ramified
    rw [he] at H'
    change (1:ℂ) = -1 at H'
    norm_num at H'
  exact orderOf_eq_prime H hn

end
end Level23.Adelic
