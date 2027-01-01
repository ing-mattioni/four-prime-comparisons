module

public import Level23.FamThetaLawGamma
public import Level23.FamLocalRatio

/-!
Weight-one transformation law on all of Γ₀(N), for every integral
positive-definite binary form with discriminant −N, N ≡ 7 mod 8 squarefree.
-/
@[expose] public section
open CongruenceSubgroup UpperHalfPlane
open scoped ModularForm MatrixGroups
namespace Level23.Artin.CubicFamily.Form
noncomputable section

variable {N : ℕ} (f : Form (N : ℝ))

theorem theta_gamma0 (hN : N%8=7) (hs : Squarefree N) : Cusp.Law N f.theta := by
  have hn : 0 < N := by omega
  apply Cusp.extend_law hN (f.theta_shear hn)
  intro γ k hc hk ho hco
  have : NeZero (N*k) := ⟨(mul_pos hn hk).ne'⟩
  have odd := (Nat.odd_iff.mpr (by omega : N%2=1)).mul ho
  exact f.theta_slash_ratio hn γ (N*k) (by rwa [Nat.cast_mul]) (dvd_mul_right N k) _
    (gaussBinary_ratio _ _ _ _ _ _ k f.discriminant hs rfl hco.symm odd (slash_coprime γ k hc))

theorem theta_slash (hN : N%8=7) (hs : Squarefree N) (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N) :
    f.theta ∣[(1:ℤ)] γ = (jacobiSym (γ 1 1) N : ℂ) • f.theta := by
  rw [← Cusp.symbol_eq γ hγ]
  exact f.theta_gamma0 hN hs γ hγ

end
end Level23.Artin.CubicFamily.Form
