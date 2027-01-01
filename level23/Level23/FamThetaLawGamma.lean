module
public import Level23.FamThetaLawSlash
public import Level23.FamCuspLaw
public import Level23.FamLocalScale

/-!
For any positive level N ≡ 7 mod 8 the binary theta series is invariant
under Γ₁(N). Squarefreeness is unnecessary for this subgroup.
-/
@[expose] public section
open CongruenceSubgroup UpperHalfPlane
open scoped ModularForm MatrixGroups
namespace Level23.Artin.CubicFamily.Form
noncomputable section

variable {N : ℕ} (f : Form (N : ℝ))

theorem discriminant : 4*f.A*f.C-f.B^2 = (N:ℤ) := by
  exact_mod_cast f.level

theorem slash_coprime (γ : SL(2,ℤ)) (k : ℕ) (hc : γ 1 0 = (N:ℤ)*k) :
    IsCoprime (γ 0 0) ((N*k:ℕ):ℤ) := by
  refine ⟨γ 1 1,-γ 0 1,?_⟩
  have he := Cusp.det γ
  rw [hc] at he
  rw [Nat.cast_mul]
  linear_combination he

theorem theta_gamma1 (hN : N%8=7) :
    ∀ γ : SL(2,ℤ), γ ∈ Gamma1 N → (f.theta ∣[(1:ℤ)] γ) = f.theta := by
  have hn : 0 < N := by omega
  apply Cusp.extend_gamma1 hN (f.theta_shear hn)
  intro γ k hc hk ho _ ha
  have : NeZero (N*k) := ⟨(mul_pos hn hk).ne'⟩
  have odd := (Nat.odd_iff.mpr (by omega : N%2=1)).mul ho
  have he : γ 0 0 ≡ 1 [ZMOD N] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by rwa [Int.cast_one])
  have hg := gaussBinary_one f.A f.B f.C (γ 0 0) (N*k) N f.discriminant odd
    (slash_coprime γ k hc) he
  have hx := f.theta_slash_ratio hn γ (N*k) (by rwa [Nat.cast_mul]) (dvd_mul_right N k)
    1 (by rwa [one_mul])
  rwa [one_smul] at hx

end
end Level23.Artin.CubicFamily.Form
