import Std

/-! Local algebra of the companion criterion in Section 9.
The ring operations use Lean's core algebra classes. The only extra hypothesis
in the classification is that a zero product has a zero factor. -/

namespace Companion
open Lean.Grind
variable {R : Type} [CommRing R]

def adj (t : R) := t - 1
def fourth (t : R) := t^2 - 3*t + 1
def fifthFactor (t : R) := t^2 - 4*t + 3
def sixth (t : R) := t^3 - 5*t^2 + 6*t - 1

theorem formal_norm (t : R) :
    t * fifthFactor t ^ 2 = 1 + fourth t * sixth t := by
  unfold fifthFactor fourth sixth
  grind

theorem formal_pairing (t y : R) :
    t * fifthFactor t * adj y = (sixth t + fourth t) * adj y := by
  unfold fifthFactor adj fourth sixth
  grind

theorem formal_error (t y : R) :
    t * (fifthFactor t - adj y)^2 = t * ((t-2)^2 - y)^2 := by
  unfold fifthFactor adj
  grind

/-- Twice the exterior square trace, with all denominators cleared. -/
def twiceW (t y : R) :=
  sixth t ^ 2 - sixth ((t-2)^2) - 2*adj y*(sixth t - adj y) - 2*adj y

theorem exterior_square (t y : R) :
    twiceW t y - 2*(adj y + fourth y - fourth t + adj t) =
      2*t*(t-2)*(t-3)*((t-2)^2-y) := by
  unfold twiceW adj fourth sixth
  grind

theorem equal_square_factor (t : R) :
    (sixth t - adj t)^2 - t^2 = t^2*(t-1)*(t-2)*(t-3)*(t-4) := by
  unfold sixth adj
  grind

theorem swap_factor (t : R) :
    fourth ((t-2)^2) - fourth t = (t-1)*(t-4)*(t^2-3*t+1) := by
  unfold fourth
  grind

/-- The diagonal and off-diagonal alternatives of the five-point law.
The last branch says the two squares are the roots of z² - 3z + 1.
The trace signs are included. No density or global lift is assumed here. -/
def Law (x z : R) : Prop :=
  (x = z ∧ (x = 0 ∨ x^2 = 1 ∨ x^2 = 4)) ∨
  (x^2 + z^2 = 3 ∧ x*z = -1)

theorem local_classification
    (zero : ∀ a b : R, a*b = 0 → a = 0 ∨ b = 0)
    (x z : R)
    (cube : x*(x^2-2) = z*(z^2-2))
    (four : fourth (x^2) = fourth (z^2))
    (five : x * fifthFactor (x^2) = x * adj (z^2)) :
    Law x z := by
  unfold fourth at four
  unfold fifthFactor adj at five
  by_cases eq : x = z
  · subst z
    left
    refine ⟨rfl, ?_⟩
    have h : x*((x^2-1)*(x^2-4)) = 0 := by grind
    rcases zero _ _ h with hz | hn
    · exact Or.inl hz
    · rcases zero _ _ hn with ha | hb
      · right; left; grind
      · right; right; grind
  · right
    have a : (x-z)*(x^2+x*z+z^2-2) = 0 := by grind
    have b : (x-z)*(x+z)*(x^2+z^2-3) = 0 := by grind
    have ne : x-z ≠ 0 := by grind
    have c := (zero _ _ a).resolve_left ne
    rcases zero _ _ b with h | h
    · have hneg := (zero _ _ h).resolve_left ne
      have hbad : x = 0 := by grind
      grind
    · grind

/-- Each permitted trace pair also satisfies the reverse fifth identity
and both decompositions of the sixth trace. -/
theorem local_converse (x z : R) (h : Law x z) :
    x*(x^2-2) = z*(z^2-2) ∧ fourth (x^2) = fourth (z^2) ∧
    x * fifthFactor (x^2) = x * adj (z^2) ∧
    z * fifthFactor (z^2) = z * adj (x^2) ∧
    sixth (x^2) = adj (z^2) + x*z ∧ sixth (z^2) = adj (x^2) + x*z := by
  unfold fourth adj fifthFactor sixth
  rcases h with ⟨rfl,hx⟩ | ⟨hs,hp⟩
  · rcases hx with h|h|h <;> grind
  · grind

#print axioms formal_norm
#print axioms formal_pairing
#print axioms formal_error
#print axioms exterior_square
#print axioms equal_square_factor
#print axioms swap_factor
#print axioms local_classification
#print axioms local_converse
end Companion
