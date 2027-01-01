module
public import Level23.HeckeOrbitFrame

/-!
The compact level group permutes the cosets. Integral finite adeles reduce
to ordinary integers modulo p. This handles the determinant, leaving SL₂
to strong approximation.
-/
@[expose] public section
open NumberField UpperHalfPlane CongruenceSubgroup OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped MatrixGroups Classical
namespace Level23.Adelic.Orbit
noncomputable section

variable (p : ℕ) (hp : p.Prime)

theorem distinct {i j : Option (Fin p)}
    (h : finiteRep p hp i * (finiteRep p hp j)⁻¹ ∈ K1) : i = j := by
  have pos : 0 < (qReal (rep p hp i * (rep p hp j)⁻¹)).det.val := by
    rw [map_mul,map_inv,map_mul,map_inv,Units.val_mul,Units.val_inv_eq_inv_val]
    exact mul_pos (rep_pos p hp i) (inv_pos.mpr (rep_pos p hp j))
  obtain ⟨γ,_,he⟩ := intersect _ pos (by rw [map_mul,map_inv]; exact h)
  let δ := (diamond p hp i)⁻¹ * γ * diamond p hp j
  have hq : heckeQ p hp i = modRat δ * heckeQ p hp j := by
    unfold δ
    rw [map_mul,map_mul,map_inv,he,rep,rep]
    group
  apply hecke_rep_unique p hp δ
  have e : (Int.castRingHom ℚ).mapMatrix (heckeRep p i) =
      (Int.castRingHom ℚ).mapMatrix ((δ : MatZ) * heckeRep p j) := by
    rw [map_mul]
    exact congrArg Units.val hq
  ext a b
  apply Int.cast_injective (α := ℚ)
  exact congrArg (fun m => m a b) e

theorem route_of_exists (k : G F) (h : ∀ i : HeckeIndices p, ∃ j : HeckeIndices p,
    finiteRep p hp i.val * k * (finiteRep p hp j.val)⁻¹ ∈ K1) : Routes p hp k := by
  choose σ hσ using h
  have hin : Function.Injective σ := by
    intro i j e
    apply Subtype.ext
    apply distinct p hp
    have H := K1.mul_mem (hσ i) (K1.inv_mem (hσ j))
    rw [e] at H
    convert H using 1
    group
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hin), hσ⟩

include hp in
theorem residue (x : F) (hx : x ∈ integers) :
    ∃ j : Fin p, ∃ b ∈ integers, x = j.val + (p : F) * b := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨q,hq⟩ := approx (qf (p : ℚ)⁻¹ * x)
  let r := qf (p : ℚ)⁻¹ * x - qf q
  have hr : x - qf (p * q) = (p : F) * r := by
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    unfold r
    rw [mul_sub,← mul_assoc, ← map_natCast qf, ← map_mul, mul_inv_cancel₀ hn,
      map_one,one_mul,map_mul]
  have hi : qf (p * q) ∈ integers := by
    rw [show qf (p * q) = x - p * r by rw [←hr]; ring]
    exact integers.sub_mem hx (integers.mul_mem (natCast_mem _ _) hq)
  obtain ⟨z,hz⟩ := (integral_rat _).mp hi
  rw [←hz,map_intCast] at hr
  let j : Fin p := ⟨(z : ZMod p).val, ZMod.val_lt _⟩
  have hd : (p : ℤ) ∣ z - j.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [j]
  obtain ⟨y,hy⟩ := hd
  refine ⟨j,r+y,integers.add_mem hq (intCast_mem _ _),?_⟩
  have hy' := congrArg (fun n : ℤ ↦ (n : F)) hy
  push_cast at hy'
  linear_combination hr + hy'

theorem upper_mem_K1 (b : F) (hb : b ∈ integers) : upper b ∈ K1 := by
  constructor
  · refine ⟨fun i j => ?_, by simpa [upper] using deep_zero, by simpa [upper] using deep_zero⟩
    fin_cases i <;> fin_cases j <;> simp [upper,hb]
  · refine ⟨fun i j => ?_, by simpa [upper] using deep_zero, by simpa [upper] using deep_zero⟩
    fin_cases i <;> fin_cases j <;> simp [upper,hb]

theorem some_val (i : Fin p) (a b : Fin 2) :
    finiteRep p hp (some i) a b = !![(1 : F), ↑i.val; 0, ↑p] a b := by
  rw [finiteRep,rep,diamond, map_one,one_mul]
  change qf (((heckeRep p (some i) a b : ℤ) : ℚ)) = _
  fin_cases a <;> fin_cases b <;> simp [heckeRep]

theorem some_diag (u : Fˣ) (hu : scale u 1 ∈ K1) (i : Fin p) :
    ∃ j : Fin p, finiteRep p hp (some i) * scale u 1 * (finiteRep p hp (some j))⁻¹ ∈ K1 := by
  have hv : u.inv ∈ integers := by simpa [scale] using hu.2.1 0 0
  have hw : u.val ∈ integers := by simpa [scale] using hu.1.1 0 0
  obtain ⟨j,r,hr,he⟩ := residue p hp (u.inv * i.val) (integers.mul_mem hv (natCast_mem _ _))
  have he' : (i.val : F) = u.val * j.val + (u.val * r) * p := by
    have h := congrArg (u.val * ·) he
    rw [← mul_assoc,u.val_inv,one_mul] at h
    rw [h]; ring
  have heq : finiteRep p hp (some i) * scale u 1 =
      upper (u.val * r) * scale u 1 * finiteRep p hp (some j) := by
    ext a b
    simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,some_val]
    fin_cases a <;> fin_cases b <;> simp [upper, scale, he']
  refine ⟨j,?_⟩
  rw [heq,mul_inv_cancel_right]
  exact K1.mul_mem (upper_mem_K1 _ (integers.mul_mem hw hr)) hu

private theorem conj_cond (γ : SL(2, ℤ)) (hg : γ ∈ Gamma0 23) (u : Fˣ)
    (hu : scale u 1 ∈ K1) :
    cond (qFinite (modRat γ) * scale u 1 * (qFinite (modRat γ))⁻¹) := by
  let m := qFinite (modRat γ)
  have he (δ : SL(2, ℤ)) (i j) : qFinite (modRat δ) i j = (δ i j : F) := by
    change qf ((δ i j : ℤ) : ℚ) = _
    rw [map_intCast]
  have hi (i j : Fin 2) : m i j ∈ integers := by rw [he]; exact intCast_mem _ _
  have hj (i j : Fin 2) : m⁻¹ i j ∈ integers := by
    unfold m
    rw [← map_inv, ← map_inv, he]
    exact intCast_mem _ _
  have hd : deep (m 1 0) := by rw [he,deep_int]; exact Gamma0_mem.mp hg
  have hw : u.val ∈ integers := by simpa [scale] using hu.1.1 0 0
  have ht := integers.sub_mem hw integers.one_mem
  have eq (i j : Fin 2) : (m * scale u 1 * m⁻¹) i j =
      (1 : G F) i j + m i 0 * (u.val - 1) * m⁻¹ 0 j := by
    have e := congrArg (fun x : G F ↦ x i j) (mul_inv_cancel m)
    simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two] at e ⊢
    simp [scale] at e ⊢
    linear_combination e
  have hd' (j : Fin 2) := deep_mul (deep_mul hd ht) (hj 0 j)
  refine ⟨fun i j => ?_,?_,?_⟩
  · rw [eq]
    exact integers.add_mem (cond_one.1 i j)
      (integers.mul_mem (integers.mul_mem (hi i 0) ht) (hj 0 j))
  · rw [eq]
    exact deep_add cond_one.2.1 (hd' 0)
  · rw [eq, add_sub_right_comm]
    exact deep_add cond_one.2.2 (hd' 1)

theorem none_diag (u : Fˣ) (hu : scale u 1 ∈ K1) :
    finiteRep p hp none * scale u 1 * (finiteRep p hp none)⁻¹ ∈ K1 := by
  have hcomm : qFinite (heckeQ p hp none) * scale u 1 =
      scale u 1 * qFinite (heckeQ p hp none) := by
    have hm (a b : Fin 2) : qFinite (heckeQ p hp none) a b = !![(p : F), 0; 0, 1] a b := by
      change qf (((heckeRep p none a b : ℤ) : ℚ)) = _
      fin_cases a <;> fin_cases b <;> simp [heckeRep]
    ext a b
    simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,hm]
    fin_cases a <;> fin_cases b <;> simp [scale,mul_comm]
  rw [finiteRep,rep,map_mul,mul_assoc _ _ (scale u 1),hcomm,mul_inv_rev,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel_right]
  refine ⟨conj_cond _ (diamond_mem _ _ _) u hu, ?_⟩
  have he : (scale u 1)⁻¹ = scale u⁻¹ 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [scale]
  rw [mul_inv_rev, inv_inv, mul_inv_rev, he, ←mul_assoc]
  exact conj_cond _ (diamond_mem _ _ _) u⁻¹ (by rw [←he]; exact K1.inv_mem hu)

theorem route_diag (u : Fˣ) (hu : scale u 1 ∈ K1) : Routes p hp (scale u 1) := by
  apply route_of_exists
  rintro ⟨_|i,hi⟩
  · exact ⟨⟨none,hi⟩,none_diag p hp u hu⟩
  obtain ⟨j,hj⟩ := some_diag p hp u hu i
  exact ⟨⟨some j,Or.inr rfl⟩,hj⟩

end
end Level23.Adelic.Orbit
