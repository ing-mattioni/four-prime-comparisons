module
public import Level23.FamCuspLimit

/-!
Weight-one slash operators of determinant two and their action on
constant terms, in the same normalization as FamHecke.
-/
@[expose] public section
open CongruenceSubgroup Matrix OMA.Mo131814 UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Topology Manifold
namespace Level23.Artin.CubicFamily.Cusp
noncomputable section

def H (i : Option (Fin 2)) := heckeR 2 Nat.prime_two i

variable {f : ℍ → ℂ} {w : ℂ}

theorem H_none (z : ℍ) : (f ∣[(1:ℤ)] H none) z = f (H none • z) := by
  rw [H, ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left (heckeR_pos 2 Nat.prime_two none)]
  simp [UpperHalfPlane.denom,heckeR_matrix,heckeRep]

theorem H_some (j : Fin 2) (z : ℍ) :
    (f ∣[(1:ℤ)] H (some j)) z = (2 : ℂ)⁻¹ * f (H (some j) • z) := by
  rw [H, ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left (heckeR_pos 2 Nat.prime_two (some j))]
  simp [UpperHalfPlane.denom,heckeR_matrix,heckeRep,mul_comm]

theorem limit_none (h : Tendsto f atImInfty (𝓝 w)) :
    Tendsto (f ∣[(1:ℤ)] H none) atImInfty (𝓝 w) := by
  have h0 : H none 1 0 = 0 := by simp [H,heckeR_matrix,heckeRep]
  exact (h.comp (tendsto_smul_atImInfty h0)).congr (fun z ↦ (H_none z).symm)

theorem limit_some (j : Fin 2) (h : Tendsto f atImInfty (𝓝 w)) :
    Tendsto (f ∣[(1:ℤ)] H (some j)) atImInfty (𝓝 ((2:ℂ)⁻¹*w)) := by
  have h0 : H (some j) 1 0 = 0 := by simp [H,heckeR_matrix,heckeRep]
  exact ((h.comp (tendsto_smul_atImInfty h0)).const_mul ((2:ℂ)⁻¹)).congr
    (fun z ↦ (H_some j z).symm)

def MinusOne (f : ℍ → ℂ) : Prop :=
  (f ∣[(1:ℤ)] H (some 0)) + (f ∣[(1:ℤ)] H (some 1)) + (f ∣[(1:ℤ)] H none) = -f

theorem minus_one (m : Parameter) {a D : ℤ} (he : a ^ 2 * D = Δ m) :
    MinusOne (theta m D) := by
  have hN := level_mod_eight m he
  have hd : ¬ 2 ∣ D.natAbs := by omega
  have hc : code m D 2 = 0 := by
    rw [code,dite_eq_left Nat.prime_two,ite_eq_right hd,
      ite_eq_right (two_family m).1,(two_family m).2]
  have hdet : detTerm m D 2 = 1 := by simp [detTerm,hc]
  have hT : fourier m D 2 = -1 := by rw [fourier_prime m D Nat.prime_two,hc]; norm_num
  apply funext
  intro z
  have h := hecke_theta m D 2 Nat.prime_two z
  simp only [Pi.add_apply,Pi.neg_apply,H_some,H_none]
  simpa only [H,hecke,Fin.sum_univ_two,hdet,hT,Int.cast_one,Int.cast_neg,one_mul,neg_mul,
    Nat.cast_ofNat] using h

theorem rearrange_some (γ δ : SL(2,ℤ)) (j : Fin 2) (s : ℤ)
    (he : heckeRep 2 (some j) * (γ : MatZ) =
      ((δ*γ : SL(2,ℤ)) : MatZ) * (heckeRep 2 (some 0) * (shift s : MatZ))) :
    ((f ∣[(1:ℤ)] H (some j)) ∣[(1:ℤ)] γ) =
      ((((f ∣[(1:ℤ)] δ) ∣[(1:ℤ)] γ) ∣[(1:ℤ)] H (some 0)) ∣[(1:ℤ)] shift s) := by
  have h : H (some j) * (γ : GL (Fin 2) ℝ) =
      ((δ*γ : SL(2,ℤ)) : GL (Fin 2) ℝ) * (H (some 0) * (shift s : GL (Fin 2) ℝ)) := by
    apply Units.ext
    have hm := congrArg (fun A : MatZ ↦ A.map (Int.castRingHom ℝ)) he
    simp only [H,Matrix.GeneralLinearGroup.coe_mul,heckeR_matrix]
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul] at hm
    exact hm
  rw [← SlashAction.slash_mul,ModularForm.SL_slash,← SlashAction.slash_mul,h,
    SlashAction.slash_mul,SlashAction.slash_mul]
  rfl

theorem rearrange_none (γ δ : SL(2,ℤ)) (t : ℤ) (he : heckeRep 2 none * (γ : MatZ) =
      ((δ*γ : SL(2,ℤ)) : MatZ) * ((shift (-t) : MatZ) * heckeRep 2 none)) :
    ((f ∣[(1:ℤ)] H none) ∣[(1:ℤ)] γ) =
      ((((f ∣[(1:ℤ)] δ) ∣[(1:ℤ)] γ) ∣[(1:ℤ)] shift (-t)) ∣[(1:ℤ)] H none) := by
  have h : H none * (γ : GL (Fin 2) ℝ) =
      ((δ*γ : SL(2,ℤ)) : GL (Fin 2) ℝ) * ((shift (-t) : GL (Fin 2) ℝ) * H none) := by
    apply Units.ext
    have hm := congrArg (fun A : MatZ ↦ A.map (Int.castRingHom ℝ)) he
    simp only [H,Matrix.GeneralLinearGroup.coe_mul,heckeR_matrix]
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul] at hm
    exact hm
  have h' : ((f ∣[(1:ℤ)] H none) ∣[(1:ℤ)] γ) =
      (((f ∣[(1:ℤ)] (δ*γ)) ∣[(1:ℤ)] shift (-t)) ∣[(1:ℤ)] H none) := by
    rw [ModularForm.SL_slash,← SlashAction.slash_mul,h,
      SlashAction.slash_mul,SlashAction.slash_mul]
    rfl
  rwa [SlashAction.slash_mul] at h'

end
end Level23.Artin.CubicFamily.Cusp
