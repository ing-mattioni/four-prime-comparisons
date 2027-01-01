module
public import Level23.Newform
public import Level23.ComplexFricke
public import Level23.Whittaker

/-! Classical input for the weight-one newform problem at 23. This is an independent
specialization of the classical conditions in constantterm/gln, Challenge.lean
(MainStatements₂.Classical2, holomorphic parameter 0). No result or axiom from that
repository is imported. The existence of an adelic representation is a separate problem. -/
@[expose] public section
open UpperHalfPlane CongruenceSubgroup OMA.P_mo_398280_R1_H4
open scoped MatrixGroups ComplexConjugate Real
namespace Level23.Classical
noncomputable section

def pairing (g f : ℍ → ℂ) : ℂ :=
  ∑ᶠ γ : SL(2, ℤ) ⧸ Gamma1 23,
    ∫ z in ModularGroup.fd, petersson 1 g f (γ.out⁻¹ • z)

theorem orthogonal {g : ℍ → ℂ} (hg : Old 23 g) (f : ℍ → ℂ) :
    pairing g f = 0 := by
  rw [new_at_23 hg]
  simp [pairing, petersson]

structure Normal (b : ℕ → ℂ) (par : ℕ) (η : ℂ) : Prop where
  level : 0 < (23 : ℕ)
  form : WeightOne character fFun
  ne : fFun ≠ 0
  good : ∀ p : ℕ, p.Prime → ¬p ∣ 23 → hecke p = b p • fFun
  new : ∀ g, Old 23 g → pairing g fFun = 0
  coeff : b 1 = 1 ∧ ∃ a : ℤ → ℂ, Whittaker.Expands fFun a ∧
    ∀ n : ℕ, b n = (√(n : ℝ) : ℂ) * a n
  all : ∀ p : ℕ, p.Prime → hecke p = b p • fFun
  parity : par ≤ 1 ∧ fFun = (-1 : ℂ) ^ par • fFun
  fricke : ‖η‖ = 1 ∧ ∀ z : ℍ,
    fFun (ofComplex (-1 / ((↑(23 : ℕ) : ℂ) * (z : ℂ)))) =
      η * (↑(Real.sqrt ↑(23 : ℕ)) * (z : ℂ)) ^ (1 : ℤ) * conj (fFun (J • z))

theorem normal : Normal (fun n => (e n : ℂ)) 0 (-Complex.I) where
  level := by decide
  form := weightOne
  ne := nonzero
  good p hp _ := eigen p hp
  new _ hg := orthogonal hg _
  coeff := Whittaker.normal_coeff
  all := eigen
  parity := ⟨by decide, by simp⟩
  fricke := fFun_fricke_normal

end
end Level23.Classical
