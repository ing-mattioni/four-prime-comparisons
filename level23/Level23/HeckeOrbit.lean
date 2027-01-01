module
public import Level23.HeckeOrbitDiag

/-!
A fixed finite Hecke operator on all of GL₂ over the adeles. The
permutation theorem works for every level element, even at p = 23.
-/
@[expose] public section
open NumberField UpperHalfPlane CongruenceSubgroup OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped MatrixGroups Classical
namespace Level23.Adelic.Orbit
noncomputable section

variable (p : ℕ) (hp : p.Prime)

theorem route_sl (l : G F) (hl : l ∈ K1) (hd : l.det = 1) : Routes p hp l := by
  have he : l ∈ closure (rationalSL : Set (G F)) := strong l hd
  let S := {m : G F | m ∈ K1 ∧ ∀ i : HeckeIndices p,
    finiteRep p hp i.val * (l * m⁻¹) * (finiteRep p hp i.val)⁻¹ ∈ K1}
  have op : IsOpen S := by
    simp only [S, Set.ofPred_and,Set.ofPred_forall]
    refine K1_open.inter (isOpen_iInter_of_finite fun i => ?_)
    exact K1_open.preimage
      ((continuous_const.mul (continuous_const.mul continuous_inv)).mul continuous_const)
  have hy : l ∈ S := ⟨hl,fun _ => by simp⟩
  obtain ⟨_,⟨hg,ha⟩,q,hq,rfl⟩ := mem_closure_iff.mp he _ op hy
  change q.det = 1 at hq
  obtain ⟨γ,hγ,eq⟩ := intersect q (by rw [det_qReal,hq]; simp) hg
  have h := route_mod p hp γ hγ
  rw [eq] at h
  have H : Routes p hp (l * (qFinite q)⁻¹) := ⟨Equiv.refl _,ha⟩
  simpa only [inv_mul_cancel_right] using route_mul p hp H h

theorem det_level (k : G F) (hk : k ∈ K1) : scale k.det 1 ∈ K1 := by
  have hi (g : G F) (hg : g ∈ K1) : cond (scale g.det 1) := by
    have d : g.det.val ∈ integers := by
      rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two]
      exact integers.sub_mem (integers.mul_mem (hg.1.1 0 0) (hg.1.1 1 1))
        (integers.mul_mem (hg.1.1 0 1) (hg.1.1 1 0))
    rw [Matrix.GeneralLinearGroup.val_det_apply] at d
    refine ⟨fun i j => ?_, by simpa [scale] using deep_zero, by simpa [scale] using deep_zero⟩
    fin_cases i <;> fin_cases j <;> simp [scale,d]
  have he : (scale k.det 1)⁻¹ = scale (k⁻¹).det 1 := by
    rw [map_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [scale]
  exact ⟨hi k hk,by rw [he]; exact hi _ (K1.inv_mem hk)⟩

theorem permutation (k : G F) (hk : k ∈ K1) : Routes p hp k := by
  have hd := det_level k hk
  have h := route_sl p hp (k * (scale k.det 1)⁻¹) (K1.mul_mem hk (K1.inv_mem hd)) (by simp)
  simpa only [inv_mul_cancel_right] using route_mul p hp h (route_diag p hp k.det hd)

theorem real_diamond (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 23)
    (g : G ℝ) (hg : 0 < g.det.val) : realValue (modReal γ * g) =
      Classical.character (γ 1 1) * realValue g := by
  have hf : fFun (modReal γ • (g • I)) =
      Classical.character (γ 1 1) * denom (modReal γ) ↑(g • I) * fFun (g • I) := by
    simpa [denom, modReal] using! Classical.transform γ hγ (g • I)
  unfold realValue
  rw [map_mul,mod_det,one_mul,mul_smul,hf,denom_cocycle_σ,σ,ite_eq_left hg,
      ContinuousAlgEquiv.refl_apply]
  have h := denom_ne_zero (modReal γ) (g • I)
  have h' := denom_ne_zero g I
  field_simp

theorem real_sum (g : G ℝ) (hg : 0 < g.det.val) :
    ∑ i : HeckeIndices p, realValue (qReal (rep p hp i.val) * g) =
      (Real.sqrt p : ℂ) * (e p : ℂ) * realValue g := by
  have hr (i : Option (Fin p)) : qReal (heckeQ p hp i) = heckeR p hp i := rfl
  have hs (j : Fin p) : qReal (rep p hp (some j)) = heckeR p hp (some j) := by
    rw [rep,diamond,map_one,one_mul,hr]
  rw [← real_eigen p hp g hg]
  by_cases h : p = 23
  · let e : Fin p ≃ HeckeIndices p := Equiv.ofBijective
      (fun b ↦ ⟨some b, Or.inr rfl⟩) (by
        constructor
        · intro a b he
          exact Option.some.inj (congrArg Subtype.val he)
        · rintro ⟨i, hi⟩
          cases i with
          | none => simp [heckeAllowed, h] at hi
          | some b => exact ⟨b, rfl⟩)
    have hzero : Classical.character (p : ZMod 23) = 0 := by
      change chi23 (p : ZMod 23) = 0
      rw [h, chi23, show chi23Val ((23 : ℕ) : ZMod 23) = 0 by decide, Int.cast_zero]
    rw [← Equiv.sum_comp e (fun i : HeckeIndices p ↦ realValue (qReal (rep p hp i.val) * g)),
      hzero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun m => realValue (m*g)) (hs b)
  · let e : Option (Fin p) ≃ HeckeIndices p :=
      { toFun := fun i ↦ ⟨i, Or.inl h⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    have ht : realValue (qReal (rep p hp none) * g) =
        Classical.character p * realValue (heckeR p hp none * g) := by
      rw [rep,map_mul,qReal_modRat,hr,mul_assoc,real_diamond _ (diamond_mem _ _ _),
        diamond_d p hp h]
      rw [map_mul,Units.val_mul]
      exact mul_pos (heckeR_pos p hp none) hg
    rw [← Equiv.sum_comp e (fun i : HeckeIndices p ↦ realValue (qReal (rep p hp i.val) * g)),
      Fintype.sum_option]
    simp [e,hs,ht,add_comm]

/-- Representatives fixed independently of the point in adelic GL₂. -/
def fixedShift (i : HeckeIndices p) : G A :=
  join 1 (finiteRep p hp i.val)⁻¹

/-- Finite sum over the right cosets with counting measure. -/
def convolution (φ : G A → ℂ) (x : G A) : ℂ :=
  ∑ i : HeckeIndices p, φ (x * fixedShift p hp i)

/-- The operator carries every right level-invariant function
to another right level-invariant function. -/
theorem convolution_right (φ : G A → ℂ)
    (hφ : ∀ x k, arch k = 1 → finitePart k ∈ K1 → φ (x * k) = φ x)
    (x k : G A) (ha : arch k = 1) (hk : finitePart k ∈ K1) :
    convolution p hp φ (x * k) = convolution p hp φ x := by
  obtain ⟨σ,hσ⟩ := permutation p hp (finitePart k) hk
  unfold convolution
  rw [← Equiv.sum_comp σ (fun i ↦ φ (x * k * fixedShift p hp i))]
  apply Finset.sum_congr rfl
  intro i _
  let m := (fixedShift p hp i)⁻¹ * k * fixedShift p hp (σ i)
  have e : x * k * fixedShift p hp (σ i) = x * fixedShift p hp i * m := by
    unfold m
    group
  rw [e]
  apply hφ
  · simp [m,fixedShift,ha]
  · simpa [m,fixedShift] using hσ i

theorem lift_convolution (x : G A) : convolution p hp lift x =
    (Real.sqrt p : ℂ) * (e p : ℂ) * lift x := by
  obtain ⟨q,hq⟩ := decomposition x
  obtain ⟨σ,hσ⟩ := permutation p hp _ hq.1
  unfold convolution
  rw [← Equiv.sum_comp σ (fun i ↦ lift (x * fixedShift p hp i)),lift_eq hq,← real_sum p hp _ hq.2]
  apply Finset.sum_congr rfl
  intro i _
  have hx : Good (x * fixedShift p hp (σ i)) (rep p hp i.val * q) := by
    constructor
    · rw [map_mul, fixedShift, map_mul, finite_join, ←mul_assoc, mul_assoc _ (qFinite q)]
      exact hσ i
    · rw [map_mul qReal, fixedShift, map_mul arch, arch_join, mul_one, mul_assoc,
        map_mul, Units.val_mul]
      exact mul_pos (rep_pos p hp i.val) hq.2
  rw [lift_eq hx, map_mul, fixedShift, map_mul arch, arch_join, mul_one, mul_assoc]

theorem root_count_convolution (x : G A) : convolution p hp lift x =
    (Real.sqrt p : ℂ) * ((@rootCount p ⟨hp⟩ : ℂ) - 1) * lift x := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [lift_convolution, all_primes]
  push_cast
  rfl

end
end Level23.Adelic.Orbit
