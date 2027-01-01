module
public import Level23.FamCuspLaw

/-!
# The three determinant-two branches at an arbitrary cusp

Use an even lower-left entry c. Squarefreeness gives an integer t
with N dividing c(d+tc). For the two branches with denominator 2 the
required integers t differ by N, so the bottom-right entries, and
hence the quadratic multipliers, agree modulo N.
-/
@[expose] public section
open CongruenceSubgroup Matrix OMA.Mo131814
open scoped MatrixGroups
namespace Level23.Artin.CubicFamily.Cusp
noncomputable section

variable {N : ℕ}

theorem shift_parameter (hN : Odd N) (hs : Squarefree N) (b c d : ℤ) :
    ∃ t : ℤ, (t : ZMod 2) = b ∧ (N:ℤ) ∣ c*(d+t*c) := by
  by_cases hc : c = 0
  · exact ⟨b,rfl,by rw [hc,zero_mul]; exact dvd_zero _⟩
  let g := N.gcd c.natAbs
  let M := N/g
  have hp : IsCoprime c (M:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact (Nat.coprime_div_gcd_of_squarefree hs (Int.natAbs_ne_zero.mpr hc)).symm
  obtain ⟨x,y,hxy⟩ := hp
  have hg : (g:ℤ) ∣ c := by rw [Int.natCast_dvd]; exact Nat.gcd_dvd_right _ _
  have hm : (g:ℤ)*M = N := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left N c.natAbs)
  let t := -d*x + (N:ℤ)*(b+d*x)
  have ho : (N : ZMod 2) = 1 := hN.natCast_zmod_two
  refine ⟨t,by simp only [t,Int.cast_add,Int.cast_mul,Int.cast_natCast,ho,Int.cast_neg]; ring,?_⟩
  have hh : (M : ℤ) ∣ d+t*c := by
    refine ⟨d*y + (g:ℤ)*(b+d*x)*c,?_⟩
    unfold t
    linear_combination -d*hxy - (b+d*x)*c*hm
  rw [← hm]
  exact mul_dvd_mul hg hh

theorem parity (γ : SL(2,ℤ)) (hc : Even (γ 1 0)) :
    (γ 0 0 : ZMod 2) = 1 ∧ (γ 1 1 : ZMod 2) = 1 := by
  have h := congrArg (Int.cast : ℤ → ZMod 2) (det γ)
  have h0 : (γ 1 0 : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (even_iff_two_dvd.mp hc)
  simp only [Int.cast_sub,Int.cast_mul,h0,mul_zero,sub_zero,Int.cast_one] at h
  have aux : ∀ a d : ZMod 2, a*d = 1 → a = 1 ∧ d = 1 := by decide
  exact aux _ _ h

theorem lower_left (δ γ : SL(2,ℤ)) :
    (δ * γ⁻¹) 1 0 = δ 1 0 * γ 1 1 - δ 1 1 * γ 1 0 := by
  change ((δ : MatZ) * (γ : MatZ).adjugate) 1 0 = _
  simp [Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg]

theorem lower_right (δ γ : SL(2,ℤ)) :
    (δ * γ⁻¹) 1 1 = δ 1 1 * γ 0 0 - δ 1 0 * γ 0 1 := by
  change ((δ : MatZ) * (γ : MatZ).adjugate) 1 1 = _
  simp [Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg,add_comm]

def lowerSymbol {N : ℕ} (γ : SL(2,ℤ)) (t : ℤ) :=
  jacobiSym ((γ 1 1 - t*γ 1 0)*γ 0 0 - 2*γ 1 0*γ 0 1) N

theorem route_some (hN : Odd N) (γ : SL(2,ℤ)) (hc : Even (γ 1 0)) (t : ℤ)
    (ht : (t : ZMod 2) = γ 0 1) (hm : (N:ℤ) ∣ γ 1 0*(γ 1 1+t*γ 1 0)) (j : Fin 2) :
    ∃ (δ : SL(2,ℤ)) (s : ℤ), δ ∈ Gamma0 N ∧
      jacobiSym (δ 0 0) N = lowerSymbol (N := N) γ t ∧
      heckeRep 2 (some j) * (γ : MatZ) =
        ((δ*γ : SL(2,ℤ)) : MatZ) * (heckeRep 2 (some 0) * (shift s : MatZ)) := by
  let s := t+(j.val:ℤ)*N
  let a := γ 0 0
  let b := γ 0 1
  let c := γ 1 0
  let d := γ 1 1
  have h0 : (c : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (even_iff_two_dvd.mp hc)
  have ho : (N : ZMod 2) = 1 := hN.natCast_zmod_two
  have ha : (a : ZMod 2) = 1 := (parity γ hc).1
  have hd : (d : ZMod 2) = 1 := (parity γ hc).2
  have hb : (2:ℤ) ∣ b + (j.val:ℤ)*d - s*(a+(j.val:ℤ)*c) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    simp [s,h0,ho,hd,ha,ht,b]
  obtain ⟨u,hu⟩ := hb
  have had : a*d-b*c = 1 := det γ
  have hdet : (a+j.val*c)*(d-s*c) - u*(2*c) = 1 := by
    linear_combination had + c*hu
  let η := mkSL (a+j.val*c) u (2*c) (d-s*c) hdet
  have hg : η * γ⁻¹ ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    rw [lower_left,ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (N:ℤ) ∣ 2*c*d - (d-s*c)*c
    obtain ⟨w,hw⟩ := hm
    change c*(d+t*c) = N*w at hw
    refine ⟨w+j.val*c^2,?_⟩
    unfold s
    linear_combination hw
  refine ⟨η * γ⁻¹,s,hg,?_,?_⟩
  · rw [symbol_eq _ hg,lower_right]
    apply jacobiSym.mod_left'
    rw [← ZMod.intCast_eq_intCast_iff']
    change (((d-s*c)*a - 2*c*b : ℤ) : ZMod N) = (((d-t*c)*a - 2*c*b : ℤ) : ZMod N)
    simp [s]
  · rw [inv_mul_cancel_right]
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [heckeRep,η,shift,mkSL,Matrix.mul_apply,Fin.sum_univ_two,a,c,d]
    · dsimp [a,b,c,d] at hu
      linear_combination hu
    · ring

theorem route_none (hN : Odd N) (γ : SL(2,ℤ)) (hc : Even (γ 1 0)) (t : ℤ)
    (hm : (N:ℤ) ∣ γ 1 0*(γ 1 1+t*γ 1 0)) :
    ∃ δ : SL(2,ℤ), δ ∈ Gamma0 N ∧ heckeRep 2 none * (γ : MatZ) =
      ((δ*γ : SL(2,ℤ)) : MatZ) * ((shift (-t) : MatZ) * heckeRep 2 none) := by
  obtain ⟨w,hw⟩ := even_iff_two_dvd.mp hc
  have hdet : γ 0 0 * (γ 1 1+t*w) - (2*γ 0 1+t*γ 0 0)*w = 1 := by
    have hh := det γ
    rw [hw] at hh
    linear_combination hh
  let η := mkSL (γ 0 0) (2*γ 0 1+t*γ 0 0) w (γ 1 1+t*w) hdet
  refine ⟨η * γ⁻¹,?_,?_⟩
  · apply Gamma0_mem.mpr
    rw [lower_left,ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (N:ℤ) ∣ w*γ 1 1 - (γ 1 1+t*w)*γ 1 0
    apply (Nat.isCoprime_iff_coprime.mpr hN.coprime_two_right).dvd_of_dvd_mul_left
    rw [hw] at hm ⊢
    convert dvd_neg.mpr hm using 1
    norm_num
    ring
  · rw [inv_mul_cancel_right]
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [heckeRep,η,shift,mkSL,Matrix.mul_apply,Fin.sum_univ_two,hw] <;> ring

end
end Level23.Artin.CubicFamily.Cusp
