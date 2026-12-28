import Isolated.Obstructions

/-! # Factoring the doubled trace equation over the complex numbers -/
noncomputable section
namespace Isolated.Obstructions

def g (z : ℂ) := (z-2)^2
def evenI (A B z : ℂ) := A*z*(z-1) + (B-1)*z + 1
def oddI (A B z : ℂ) := A*(z-1) + B

def ev (A B z : ℂ) :=
  (4-z)*(evenI A B z)^4 - 4*(evenI A B z)^2 + z*(evenI A B (g z))^2

def od (A B z : ℂ) :=
  (4-z)*z^2*(oddI A B z)^4 - 4*z*(oddI A B z)^2 +
    z*g z*(oddI A B (g z))^2

variable {A z : ℂ}

set_option maxHeartbeats 1500000

theorem plus_ev (hz : z ≠ 0) (h1 : z-1 ≠ 0) :
    ev A 1 z =
      z^4*(4-z)*(z-1)^4*A*evenPlus A z⁻¹ (z-1)⁻¹ := by
  unfold ev evenI g evenPlus
  field_simp
  ring

theorem minus_ev (hz : z ≠ 0) (h1 : z-1 ≠ 0) :
    ev A (-1) z =
      z^4*(4-z)*(z-1)^4*(A-1)*evenMinus A z⁻¹ (z-1)⁻¹ := by
  unfold ev evenI g evenMinus
  field_simp
  ring

theorem zero_ev (hz : z ≠ 0) (h1 : z-1 ≠ 0) :
    ev A 0 z =
      z^4*(4-z)*(z-1)^4*A*evenZero A z⁻¹ (z-1)⁻¹ := by
  unfold ev evenI g evenZero
  field_simp
  ring

theorem plus_od (hz : z ≠ 0) (h1 : z-1 ≠ 0) :
    od A 1 z =
      z^2*(4-z)*(z-1)^4*(A*(A+1))*oddPlus A z⁻¹ (z-1)⁻¹ := by
  unfold od oddI g oddPlus
  field_simp
  ring

theorem zero_od (hz : z ≠ 0) (h1 : z-1 ≠ 0) :
    od A 0 z =
      z^2*(4-z)*(z-1)^4*A^2*oddZero A z⁻¹ (z-1)⁻¹ := by
  unfold od oddI g oddZero
  field_simp
  ring

end Isolated.Obstructions
