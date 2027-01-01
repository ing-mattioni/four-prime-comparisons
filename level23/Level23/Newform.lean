module
public import Level23.HeckeIdentity
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.Petersson

/-! Classical weight-one newness for the level-23 eta product.
The weight-one transformation law alone kills every possible oldform. -/
@[expose] public section
open UpperHalfPlane CongruenceSubgroup OMA.P_mo_398280_R1_H4 OMA.Mo131814 OMA.S_mo_131814
open scoped MatrixGroups ModularForm Topology Manifold
namespace Level23.Classical
noncomputable section

def character : DirichletCharacter ℂ 23 where
  toFun := chi23
  map_one' := chi23_one
  map_mul' := chi23_mul
  map_nonunit' a ha := by
    let : Fact (Nat.Prime 23) := ⟨by decide⟩
    rw [isUnit_iff_ne_zero, not_ne_iff] at ha
    rw [ha]
    simp [chi23, show chi23Val 0 = 0 by decide]

def cusp : CuspForm (Gamma1 23) 1 where
  toFun := fFun
  slash_action_eq' A hA := by
    rcases hA with ⟨γ,hγ,rfl⟩
    change fFun ∣[(1:ℤ)] γ = fFun
    rw [fFun_slash_gamma0 γ (Gamma1_in_Gamma0 _ hγ), ((Gamma1_mem _ _).mp hγ).1,
      chi23_one, one_smul]
  holo' := fCusp.holo'
  zero_at_cusps' {c} hc := by
    have hle : (Gamma1 23 : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := fun A ⟨γ, _, hγ⟩ ↦ ⟨γ, hγ⟩
    have hc' : IsCusp c 𝒮ℒ := hc.mono hle
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    exact fun γ _ => fFun_limit γ

theorem transform (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 23) (z : ℍ) :
    fFun (γ • z) = character (γ 1 1) * (γ 1 0 * (z : ℂ) + γ 1 1) * fFun z := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  have hd := congrArg (fun x : ℤ ↦ (x : ZMod 23)) hdet
  push_cast at hd
  rw [Gamma0_mem.mp hγ, mul_zero, sub_zero] at hd
  have hc : character (γ 1 1) = chi23 (γ 0 0) := by
    change chi23 _ = _
    rw [← inv_eq_of_mul_eq_one_right hd, chi23_inv]
  have h := congrFun (fFun_slash_gamma0 γ hγ) z
  rw [ModularForm.SL_slash_apply, zpow_neg_one, ← div_eq_mul_inv,
    div_eq_iff (denom_ne_zero _ _), Pi.smul_apply, smul_eq_mul] at h
  rw [h, hc]
  simp [denom, mul_right_comm]

theorem nonzero : fFun ≠ 0 := by
  intro h
  let z : ℍ := default
  apply etaProduct_ne_zero z
  unfold etaProduct
  rw [← theta_eta, h, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0)]

def hecke (p : ℕ) (z : ℍ) : ℂ :=
  character p * fFun (ofComplex (p * z)) +
    (∑ j ∈ Finset.range p, fFun (ofComplex (((z : ℂ) + j) / p))) / p

theorem eigen (p : ℕ) (hp : p.Prime) : hecke p = (e p : ℂ) • fFun := by
  funext z
  have hT : TOne p hp z = (e p : ℂ) * fFun z := by
    apply (TOne_series p hp z).unique
    simpa only [smul_eq_mul, theta_eta_coeff, hecke_coefficient p hp, mul_assoc, qOne]
      using (b_series z).mul_left (e p : ℂ)
  rw [Pi.smul_apply, smul_eq_mul, ← hT, TOne_apply, hecke, add_comm, div_eq_inv_mul,
    ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← heckeR_smul_some p hp i, ofComplex_apply]
  · rw [← heckeR_smul_none p hp, ofComplex_apply]
    rfl

def WeightOne {M : ℕ} (ψ : DirichletCharacter ℂ M) (g : ℍ → ℂ) : Prop :=
  (∃ h : CuspForm (Gamma1 M) 1, ⇑h = g) ∧ ∀ γ ∈ Gamma0 M, ∀ z : ℍ,
    g (γ • z) = ψ (γ 1 1) * (γ 1 0 * (z : ℂ) + γ 1 1) * g z

theorem weightOne : WeightOne character fFun := ⟨⟨cusp, rfl⟩, transform⟩

def Old (N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ (M d : ℕ) (ψ : DirichletCharacter ℂ M) (g : ℍ → ℂ),
    M < N ∧ M * d ∣ N ∧ WeightOne ψ g ∧ f = fun z : ℍ => g (ofComplex (d * z))

theorem prime_old_zero {N : ℕ} (hp : N.Prime) {f : ℍ → ℂ} (hf : Old N f) : f = 0 := by
  obtain ⟨M, d, ψ, g, hlt, hd, hg, rfl⟩ := hf
  have hM : M = 1 := (hp.eq_one_or_self_of_dvd M ((dvd_mul_right M d).trans hd)).resolve_right
    hlt.ne
  subst M
  have hz (z : ℍ) : g z = 0 := by
    have hn : (-1 : SL(2, ℤ)) ∈ Gamma0 1 := Gamma0_mem.mpr (Subsingleton.elim _ _)
    have h := hg.2 _ hn z
    rw [show (((-1 : SL(2, ℤ)) 1 1 : ℤ) : ZMod 1) = 1 from Subsingleton.elim _ _, map_one] at h
    simp at h
    linear_combination h / 2
  exact funext fun _ => hz _

theorem new_at_23 {f : ℍ → ℂ} (hf : Old 23 f) : f = 0 :=
  prime_old_zero (by decide) hf

end
end Level23.Classical
