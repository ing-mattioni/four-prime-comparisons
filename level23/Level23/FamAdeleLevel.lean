module
public import Level23.AdelicLevel

@[expose] public section
open NumberField IsDedekindDomain CongruenceSubgroup
open scoped MatrixGroups NumberField.AdeleRing

namespace Level23.Adelic.LevelN
noncomputable section

/-- Divisibility by N in the profinite integers. -/
def deep (N : ℕ) (x : F) := ∃ y ∈ integers, x = N * y

variable {N : ℕ}

theorem deep_zero (N : ℕ) : deep N 0 := ⟨0, integers.zero_mem, by simp⟩

theorem deep_add {x y : F} (hx : deep N x) (hy : deep N y) : deep N (x + y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a+b, integers.add_mem ha hb, (mul_add _ _ _).symm⟩

theorem deep_mul {x y : F} (hx : deep N x) (hy : y ∈ integers) : deep N (x * y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a*y, integers.mul_mem ha hy, mul_assoc _ _ _⟩

theorem deep_int [NeZero N] (x : ℤ) : deep N (x : F) ↔ (x : ZMod N) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · rintro ⟨y,hy,hxy⟩
    have e : qf ((N : ℚ)⁻¹ * x) = y := by
      rw [map_mul, map_intCast, hxy, ← mul_assoc]
      have h : qf ((N : ℚ)⁻¹) * N = 1 := by
        simpa only [map_mul, map_natCast, map_one] using congrArg qf (inv_mul_cancel₀ hn)
      rw [h, one_mul]
    obtain ⟨z,hz⟩ := (integral_rat _).mp (e.symm ▸ hy)
    refine ⟨z, ?_⟩
    have he : (x : ℚ) = N * z := by rw [hz]; field_simp
    exact_mod_cast he
  · rintro ⟨y,rfl⟩
    exact ⟨y, intCast_mem _ _, by push_cast; rfl⟩

def cond (N : ℕ) (g : G F) := (∀ i j, g i j ∈ integers) ∧ deep N (g 1 0) ∧ deep N (g 1 1 - 1)

theorem cond_one (N : ℕ) : cond N 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [Units.val_one, Matrix.one_apply]
    split <;> simp
  · simpa using deep_zero N
  · simpa using deep_zero N

theorem cond_mul {g h : G F} (hg : cond N g) (hh : cond N h) : cond N (g * h) := by
  obtain ⟨hg,hc,hd⟩ := hg
  obtain ⟨hh,hc',hd'⟩ := hh
  unfold cond
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨fun i j => integers.add_mem (integers.mul_mem (hg _ _) (hh _ _))
    (integers.mul_mem (hg _ _) (hh _ _)), ?_, ?_⟩
  · rw [mul_comm (g 1 1)]
    exact deep_add (deep_mul hc (hh _ _)) (deep_mul hc' (hg _ _))
  · rw [show g 1 0 * h 0 1 + g 1 1 * h 1 1 - 1 =
        g 1 0 * h 0 1 + ((g 1 1 - 1) * h 1 1 + (h 1 1 - 1)) by ring]
    exact deep_add (deep_mul hc (hh _ _)) (deep_add (deep_mul hd (hh _ _)) hd')

def K1 (N : ℕ) : Subgroup (G F) where
  carrier := {g | cond N g ∧ cond N g⁻¹}
  one_mem' := ⟨cond_one N, by simpa using cond_one N⟩
  mul_mem' hg hh := ⟨cond_mul hg.1 hh.1, by rw [mul_inv_rev]; exact cond_mul hh.2 hg.2⟩
  inv_mem' hg := ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

theorem integral_det (q : G ℚ) (hq : cond N (qFinite q)) :
    ∃ z : ℤ, (z : ℚ) = q.det.val := by
  apply (integral_rat _).mp
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]
  change (qFinite q).val.det ∈ integers
  rw [Matrix.det_fin_two]
  exact integers.sub_mem (integers.mul_mem (hq.1 _ _) (hq.1 _ _))
    (integers.mul_mem (hq.1 _ _) (hq.1 _ _))

theorem det_one (q : G ℚ) (hpos : 0 < (qReal q).det.val) (hk : qFinite q ∈ K1 N) :
    q.det.val = 1 := by
  obtain ⟨z,hz⟩ := integral_det q hk.1
  obtain ⟨w,hw⟩ := integral_det (N := N) q⁻¹ (by rw [map_inv]; exact hk.2)
  have he : z * w = 1 := by
    have H : (z : ℚ) * w = 1 := by rw [hz,hw,map_inv]; exact q.det.val_inv
    exact_mod_cast H
  have hp : (0 : ℝ) < z := by rw [det_qReal, ← hz] at hpos; exact_mod_cast hpos
  rcases Int.isUnit_iff.mp (show IsUnit z from ⟨⟨z,w,he,by rw [mul_comm]; exact he⟩, rfl⟩) with h | h
  · rw [← hz, h]; simp
  · norm_num [h] at hp

variable [NeZero N]

theorem intersect (q : G ℚ) (hpos : 0 < (qReal q).det.val) (hk : qFinite q ∈ K1 N) :
    ∃ γ ∈ Gamma1 N, modRat γ = q := by
  have hn := det_one q hpos hk
  choose z hz using fun i j => (integral_rat (q i j)).mp (hk.1.1 i j)
  let m := Matrix.of z
  have hm : m.det = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at hn
    rw [Matrix.det_fin_two]
    have h : ((z 0 0 : ℚ) * z 1 1 - z 0 1 * z 1 0) = 1 := by simp only [hz]; exact hn
    exact_mod_cast h
  let γ : SL(2, ℤ) := ⟨m, hm⟩
  have hγ : modRat γ = q := by ext i j; exact hz i j
  refine ⟨γ, ?_, hγ⟩
  have hc : deep N (qf (q 1 0)) := hk.1.2.1
  have hd : deep N (qf (q 1 1) - 1) := hk.1.2.2
  rw [← hz, map_intCast, deep_int] at hc
  rw [← hz, map_intCast, ← Int.cast_one (R := F), ← Int.cast_sub, deep_int,
    Int.cast_sub, Int.cast_one, sub_eq_zero] at hd
  refine (Gamma1_mem _ _).mpr ⟨?_,hd,hc⟩
  have hdet := congrArg (fun x : ℤ => (x : ZMod N)) hm
  rw [Matrix.det_fin_two] at hdet
  change (z 0 0 : ZMod N) = 1
  simpa [m,hd,hc] using hdet

theorem mod_mem (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 N) : cond N (qFinite (modRat γ)) := by
  obtain ⟨_,hd,hc⟩ := (Gamma1_mem _ _).mp hγ
  have he (i j) : qFinite (modRat γ) i j = (γ i j : F) := by
    change qf ((γ i j : ℤ) : ℚ) = _
    rw [map_intCast]
  simp only [cond, he]
  refine ⟨fun i j => intCast_mem _ _, (deep_int _).mpr hc, ?_⟩
  rw [← Int.cast_one (R := F), ← Int.cast_sub, deep_int, Int.cast_sub, Int.cast_one, hd, sub_self]

theorem mod_K1 (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 N) : qFinite (modRat γ) ∈ K1 N := by
  refine ⟨mod_mem γ hγ, ?_⟩
  rw [← map_inv, ← map_inv]
  exact mod_mem _ ((Gamma1 _).inv_mem hγ)

end
end Level23.Adelic.LevelN
