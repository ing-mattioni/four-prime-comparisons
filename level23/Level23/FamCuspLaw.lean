module
public import Level23.FamHecke
public import Level23.FamLocalNebentypus

/-!
# Reduction to matrices with a positive lower-left entry Nk

For ad-bNk = 1, replacing k by k + ad(1-k) gives 1 + bNk(1-k).
This is 1 modulo 2N. A further lower shear makes it positive without
changing that congruence or the top row.
-/
@[expose] public section
open UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm
namespace Level23.Artin.CubicFamily.Cusp
noncomputable section

def Law (N : ℕ) (f : ℍ → ℂ) : Prop := ∀ γ : SL(2,ℤ), γ ∈ Gamma0 N →
    (f ∣[(1:ℤ)] γ) = (jacobiSym (γ 0 0) N : ℂ) • f

def shear (N : ℕ) (t : ℤ) := OMA.Mo131814.mkSL 1 0 (N*t) 1 (by ring)
def shift (t : ℤ) := OMA.Mo131814.mkSL 1 t 0 1 (by ring)

variable {N : ℕ}

theorem det (γ : SL(2,ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using γ.property

theorem signs (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N) :
    jacobiSym (γ 0 0) N = 1 ∨ jacobiSym (γ 0 0) N = -1 := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  apply jacobiSym.eq_one_or_neg_one
  apply Int.isCoprime_iff_gcd_eq_one.mp
  refine ⟨γ 1 1,-γ 0 1 * k,?_⟩
  have hd := det γ
  rw [hk] at hd
  linear_combination hd

theorem symbol_eq (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N) :
    jacobiSym (γ 0 0) N = jacobiSym (γ 1 1) N := by
  have h : jacobiSym (γ 0 0 * γ 1 1) N = 1 := by
    refine Eq.trans ?_ (jacobiSym.one_left N)
    apply jacobiSym.mod_left'
    rw [← ZMod.intCast_eq_intCast_iff', sub_eq_iff_eq_add.mp (det γ)]
    simp [Gamma0_mem.mp hγ]
  rw [jacobiSym.mul_left] at h
  rcases signs γ hγ with he|he <;> rw [he] at h ⊢ <;> omega

theorem adjust (hN : 1 < N) (a b k d : ℤ) (he : a*d - b*(N*k) = 1) :
    ∃ (u : ℤ) (l : ℕ), k + u*a = (l:ℤ) ∧ 0 < l ∧ Odd l ∧ l.Coprime N := by
  have ha : a ≠ 0 := by
    intro h
    have hh : (N : ℤ) ∣ 1 := by
      refine ⟨-b*k,?_⟩
      rw [h] at he
      linear_combination -he
    have h' : N ∣ 1 := by exact_mod_cast hh
    exact hN.ne' (Nat.eq_one_of_dvd_one h')
  let x := k + d*(1-k)*a
  let u := d*(1-k) + 2*N*a*(x^2+1)
  have heven : Even (k*(1-k)) := by
    rcases Int.even_or_odd k with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨j*(1-(j+j)),by ring⟩
    · exact ⟨-(2*j+1)*j,by ring⟩
  obtain ⟨t,ht⟩ := heven
  let y := b*t+a^2*(x^2+1)
  have hmod : k + u*a = 1 + 2*N*y := by
    unfold u y
    linear_combination (1-k)*he + b*N*ht
  have hpos : 0 < k + u*a := by
    have h₁ : 1 ≤ a^2 := by have := sq_pos_of_ne_zero ha; omega
    have h₂ : (1:ℤ) ≤ N := by omega
    have h₃ : (1:ℤ) ≤ N*a^2 := one_le_mul_of_one_le_of_one_le h₂ h₁
    have h₄ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ x^2+1)
    rw [show k + u*a = x+2*(N*a^2)*(x^2+1) by unfold u x; ring]
    nlinarith [sq_nonneg (x+1)]
  refine ⟨u,(k+u*a).toNat,(Int.toNat_of_nonneg hpos.le).symm,by omega,?_,?_⟩
  · rw [← Int.odd_coe_nat, Int.toNat_of_nonneg hpos.le,hmod]
    exact ⟨N*y,by ring⟩
  · apply Nat.isCoprime_iff_coprime.mp
    rw [Int.toNat_of_nonneg hpos.le,hmod]
    exact ⟨1,-2*y,by ring⟩

theorem good_shear (hN : 1 < N) (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N) :
    ∃ (u : ℤ) (l : ℕ), (shear N u * γ) 1 0 = (N : ℤ)*l ∧
      0 < l ∧ Odd l ∧ l.Coprime N := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hd := det γ
  rw [hk] at hd
  obtain ⟨u,l,he,hl,ho,hc⟩ := adjust hN _ _ _ _ hd
  refine ⟨u,l,?_,hl,ho,hc⟩
  change ((shear N u : OMA.Mo131814.MatZ) * (γ : OMA.Mo131814.MatZ)) 1 0 = _
  simp [shear, OMA.Mo131814.mkSL, Matrix.mul_apply, Fin.sum_univ_two, hk, ← he]
  ring

theorem shear_top (γ : SL(2,ℤ)) (u : ℤ) :
    (shear N u * γ) 0 0 = γ 0 0 := by
  change ((shear N u : OMA.Mo131814.MatZ) * (γ : OMA.Mo131814.MatZ)) 0 0 = _
  simp [shear,OMA.Mo131814.mkSL,Matrix.mul_apply,Fin.sum_univ_two]

variable {f : ℍ → ℂ}

theorem extend_law (hN : N%8=7)
    (hu : ∀ (γ : SL(2,ℤ)) (t : ℤ), γ 0 0 = 1 → γ 0 1 = 0 →
      γ 1 0 = (N : ℤ)*t → γ 1 1 = 1 → (f ∣[(1:ℤ)] γ) = f)
    (h : ∀ (γ : SL(2,ℤ)) (k : ℕ), γ 1 0 = (N : ℤ)*k → 0 < k → Odd k → k.Coprime N →
      (f ∣[(1:ℤ)] γ) = (jacobiSym (γ 0 0) N : ℂ) • f) :
    Law N f := by
  intro γ hγ
  obtain ⟨u,l,he,hl,ho,hc⟩ := good_shear (by omega : 1 < N) γ hγ
  have hh := h _ _ he hl ho hc
  rwa [SlashAction.slash_mul,hu _ u rfl rfl rfl rfl,shear_top] at hh

theorem extend_gamma1 (hN : N%8=7)
    (hu : ∀ (γ : SL(2,ℤ)) (t : ℤ), γ 0 0 = 1 → γ 0 1 = 0 →
      γ 1 0 = (N : ℤ)*t → γ 1 1 = 1 → (f ∣[(1:ℤ)] γ) = f)
    (h : ∀ (γ : SL(2,ℤ)) (k : ℕ), γ 1 0 = (N : ℤ)*k → 0 < k → Odd k → k.Coprime N →
      (γ 0 0 : ZMod N) = 1 → (f ∣[(1:ℤ)] γ) = f) :
    ∀ γ : SL(2,ℤ), γ ∈ Gamma1 N → (f ∣[(1:ℤ)] γ) = f := by
  intro γ hγ
  obtain ⟨ha,_,hc⟩ := (Gamma1_mem N γ).mp hγ
  obtain ⟨u,l,he,hl,ho,hco⟩ := good_shear (by omega : 1 < N) γ (Gamma0_mem.mpr hc)
  have hh := h _ _ he hl ho hco (by rw [shear_top]; exact ha)
  rwa [SlashAction.slash_mul,hu _ u rfl rfl rfl rfl] at hh

end
end Level23.Artin.CubicFamily.Cusp
