module
public import Level23.FamPrimitive
public import Level23.FamClassical
public import Level23.FamOld

/-! No nonzero weight-one form with this character is in the old span. -/
@[expose] public section
open UpperHalfPlane CongruenceSubgroup
namespace Level23.Artin.CubicFamily
noncomputable section

def oldSpace (N : ℕ) := Submodule.span ℂ {f : ℍ → ℂ | Level23.Classical.Old N f}

theorem System.newness {m : Parameter} (h : System m) : formFun m ∉ oldSpace (level m) := by
  let _ : NeZero (level m) := ⟨(level_pos m).ne'⟩
  apply primitive_excludes_span (N := level m) (S := {f | Level23.Classical.Old (level m) f}) h.arithmetic.quadratic.1 h.eigenform.weight.2
    (theta_nonzero m (disc m))
  exact fun _ hg => old_transforms hg

end
end Level23.Artin.CubicFamily
