module
public import Level23.AdelicOmega

/-! Correct a Γ₀ matrix by a finite scalar at 23, without disturbing
the real coordinate. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Matrix.GeneralLinearGroup UpperHalfPlane
open CongruenceSubgroup
open scoped MatrixGroups
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

private theorem residue_unit (d : ℤ) (hd : (d : ZMod 23) ≠ 0) :
    ∃ u : Aˣ, realUnit u = 1 ∧
      (∀ w, ‖pv w (finiteUnit u).val‖ = 1) ∧ deep ((d : F) * (finiteUnit u).val - 1) := by
  have hn : ‖(d : localRing place23)‖ = 1 := by
    refine le_antisymm (Padic.norm_int_le_one _) (not_lt.mp ?_)
    rw [Padic.norm_intCast_lt_one_iff,prime23]
    exact fun h => hd (ZMod.intCast_zmod_eq_zero_iff_dvd d 23 |>.mpr h)
  have hd0 : (d : place23.adicCompletion ℚ) ≠ 0 := by
    intro he
    have H := congrArg (pad place23) he
    rw [map_intCast,map_zero] at H
    rw [H,norm_zero] at hn
    exact zero_ne_one hn
  let r := (Units.mk0 _ hd0)⁻¹
  let u := asIdele place23 r
  have he : pv place23 (finiteUnit u).val = (d : localRing place23)⁻¹ := by
    rw [pv_single_self]
    change pad place23 (d : place23.adicCompletion ℚ)⁻¹ = _
    rw [map_inv₀,map_intCast]
  have hu (w : Place) : ‖pv w (finiteUnit u).val‖ = 1 := by
    by_cases hw : w = place23
    · subst w; rw [he,norm_inv,hn,inv_one]
    rw [pv_single_ne hw,norm_one]
  refine ⟨u,Units.ext (real_asIdele _ _),hu,?_⟩
  rw [deep_iff,integral_iff]
  intro w
  rw [map_mul, pv_rat, Rat.cast_inv, Rat.cast_ofNat, norm_mul,norm_inv,
      map_sub,map_mul,map_intCast,map_one]
  by_cases hw : w = place23
  · subst w
    have hne : (d : localRing place23) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    rw [he,mul_inv_cancel₀ hne,sub_self,norm_zero,mul_zero]
    norm_num
  have h23 : ‖(23 : localRing w)‖ = 1 := by simpa [prime23] using other_norm hw
  rw [h23,inv_one,one_mul,sub_eq_add_neg]
  apply (Padic.nonarchimedean _ _).trans
  rw [norm_neg,norm_one,norm_mul,hu,mul_one]
  exact max_le (Padic.norm_int_le_one _) le_rfl

private theorem finite_condition (g : SL(2,ℤ)) (hg : g ∈ Gamma0 23) (w : Fˣ)
    (hw : w.val ∈ integers) (hd : deep ((g 1 1 : F) * w.val - 1)) :
    cond (qFinite (modRat g) * scalar2 w) := by
  have he (i j) : (qFinite (modRat g) * scalar2 w) i j = (g i j : F) * w.val := by
    rw [Units.val_mul, scalar2, coe_scalar]
    change ((qFinite (modRat g)).val * Matrix.diagonal (fun _ : Fin 2 => w.val)) i j = _
    rw [Matrix.mul_diagonal]
    change qf ((g i j : ℤ) : ℚ) * w.val = _
    rw [map_intCast]
  simp only [cond,he]
  exact ⟨fun _ _ => integers.mul_mem (intCast_mem _ _) hw,
      deep_mul ((deep_int _).mpr (Gamma0_mem.mp hg)) hw,hd⟩

theorem finite_correction (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 23) :
    ∃ u : Aˣ, realUnit u = 1 ∧ qFinite (modRat γ) * scalar2 (finiteUnit u) ∈ K1 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  have he := congrArg (fun x : ℤ ↦ (x : ZMod 23)) hdet
  push_cast at he
  rw [Gamma0_mem.mp hγ,mul_zero,sub_zero] at he
  obtain ⟨u,hr,hu,hd⟩ := residue_unit _ (right_ne_zero_of_mul_eq_one he)
  let v := finiteUnit u
  have hv := (integral_iff v.val).mpr fun w => (hu w).le
  have hi := (integral_iff (v⁻¹).val).mpr fun w => by rw [pv_inv,norm_inv,hu,inv_one]
  have hD : deep ((γ 0 0 : F) * γ 1 1 - 1) := by
    rw [← Int.cast_mul,← Int.cast_one (R := F),← Int.cast_sub,deep_int,Int.cast_sub,
      Int.cast_mul,Int.cast_one,he,sub_self]
  have hf : deep ((γ 0 0 : F) * (v⁻¹).val - 1) := by
    have H := deep_mul (deep_add (deep_mul hd (intCast_mem integers (γ 0 0)))
      (deep_neg (deep_mul hD hv))) hi
    have ha := deep_neg H
    change deep (-((((γ 1 1 : F) * v.val - 1) * (γ 0 0 : F) +
      -(((γ 0 0 : F) * γ 1 1 - 1) * v.val)) * (v⁻¹).val)) at ha
    convert ha using 1
    have h := v.val_inv
    change v.val * (v⁻¹).val = 1 at h
    linear_combination h
  refine ⟨u,hr,finite_condition _ hγ _ hv hd,?_⟩
  change cond ((qFinite (modRat γ) * scalar2 v)⁻¹)
  rw [mul_inv_rev, ← map_inv scalar2 v, ← map_inv qFinite, ← map_inv modRat, scalar2, scalar_commute]
  apply finite_condition _ ((Gamma0 _).inv_mem hγ) _ hi
  have ht : (γ⁻¹) 1 1 = γ 0 0 := by
    rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]; rfl
  rw [ht]
  exact hf

end
end Level23.Adelic
