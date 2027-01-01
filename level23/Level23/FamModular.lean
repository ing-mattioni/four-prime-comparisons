module
public import Level23.FamBound
public import Level23.Newform

/-! Transporting modular transformation laws through the class theta sum. -/
@[expose] public section
open NumberField UpperHalfPlane CongruenceSubgroup OMA.Mo131814
open scoped MatrixGroups ModularForm Topology Manifold
namespace Level23.Artin.CubicFamily
noncomputable section

variable {N : ℕ} {m : Parameter} {a D : ℤ}

theorem Cusp.Law.gamma1 {f : ℍ → ℂ} (h : Cusp.Law N f)
    (γ : SL(2,ℤ)) (hg : γ ∈ Gamma1 N) : (f ∣[(1:ℤ)] γ) = f := by
  have he : jacobiSym (γ 0 0) N = jacobiSym 1 N := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    rw [Int.cast_one]
    exact ((Gamma1_mem N γ).mp hg).1
  rw [h _ (Gamma1_in_Gamma0 _ hg),he,jacobiSym.one_left,Int.cast_one,one_smul]

theorem Lattices.law {K : Type} [Field K] [NumberField K]
    (l : Lattices K N) {c : ClassGroup (𝓞 K) →* ℂ}
    (hn : 0 < N) (hc : c ≠ 1) (h : LocalEquality m D c)
    (hf : ∀ d, Cusp.Law N (l.form d).theta) : Cusp.Law N (theta m D) := by
  let _ := l.units
  have hu : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hn' : 0 < (N : ℝ) := by positivity
  intro γ hγ
  funext z
  apply mul_left_cancel₀ hu
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul,← mul_assoc,
    ← l.theta_lattices c hn' hc h, mul_left_comm (Nat.card (𝓞 K)ˣ : ℂ),
    ← l.theta_lattices c hn' hc h, Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have he := congrFun (hf d γ hγ) z
  rw [ModularForm.SL_slash_apply,Pi.smul_apply,smul_eq_mul] at he
  rw [mul_assoc,he,mul_left_comm]

theorem transformation (he : a ^ 2 * D = Δ m) (hl : Cusp.Law D.natAbs (theta m D))
    (γ : SL(2,ℤ)) (hg : γ ∈ Gamma0 D.natAbs) (z : ℍ) :
    theta m D (γ • z) = nebentypus D (γ 1 1) * (γ 1 0 * (z : ℂ) + γ 1 1) * theta m D z := by
  have h := congrFun (hl γ hg) z
  rw [ModularForm.SL_slash_apply, zpow_neg_one, ← div_eq_mul_inv,
    div_eq_iff (denom_ne_zero _ _), Pi.smul_apply, smul_eq_mul] at h
  rw [h, Cusp.symbol_eq γ hg,nebentypus_int (negative_factor m he)]
  simp [UpperHalfPlane.denom,mul_right_comm]

theorem eigen (he : a ^ 2 * D = Δ m) (p : ℕ) (hp : p.Prime) (z : ℍ) :
    nebentypus D p * theta m D (ofComplex (p * z)) +
      (∑ j ∈ Finset.range p, theta m D (ofComplex (((z : ℂ) + j) / p))) / p =
        fourier m D p * theta m D z := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← hecke_theta m D p hp, hecke, add_comm, div_eq_inv_mul, nebentypus_prime m he,
    ← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← heckeR_smul_some p hp i, ofComplex_apply]
  · rw [← heckeR_smul_none p hp, ofComplex_apply]

def cuspForm (hl : Cusp.Law D.natAbs (theta m D))
    (hz : ∀ γ : SL(2,ℤ), IsZeroAtImInfty (theta m D ∣[(1:ℤ)] γ)) :
    CuspForm (Gamma1 D.natAbs) 1 where
  toFun := theta m D
  slash_action_eq' _ h := by
    rcases h with ⟨γ,hγ,rfl⟩
    exact hl.gamma1 γ hγ
  holo' := theta_holomorphic m D
  zero_at_cusps' {x} hx := by
    have hle : (Gamma1 D.natAbs : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := fun _ ⟨γ, _, hγ⟩ ↦ ⟨γ,hγ⟩
    have hx' : IsCusp x 𝒮ℒ := hx.mono hle
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hx']
    exact fun γ _ => hz γ

end
end Level23.Artin.CubicFamily
