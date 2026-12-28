import Isolated.Basic
import Mathlib.Analysis.Complex.Basic

/-! # The five normalized obstructions

Inverting the two distances from the interpolation nodes 0 and 1 reduces
the auxiliary polynomial to a cubic or a quadratic in one parameter A.
Here u = 1/z and v = 1/(z-1). The difference v-u is uv.
-/
noncomputable section
namespace Isolated.Obstructions

def evenPlus (A u v : ℂ) : ℂ :=
  A^3 + (4*(v-u))*A^2 + (-1-20*(v-u)+6*v^2+8*u-10*u^2+36*u^3)*A +
    (-8*(v-u)+2*v^2+6*u^2+4*u^3)

def evenMinus (A u v : ℂ) : ℂ :=
  A^3 + (1-4*(v+u))*A^2 + (6*v^2-10*u^2+36*u^3)*A +
    (48*(v-u)-20*v^2-28*u^2-8*u^3)

def evenZero (A u v : ℂ) : ℂ :=
  A^3 + (-4*u)*A^2 + (-1-8*(v-u)+8*u-10*u^2+36*u^3)*A +
    (8*(v-u)-6*u^2-20*u^3)

def oddPlus (A u v : ℂ) : ℂ :=
  A^2 + (-1+4*v)*A + (-8*(v-u)+6*v^2)

def oddZero (A u v : ℂ) : ℂ :=
  A^2 + (-1-4*v+8*u)

end Isolated.Obstructions
