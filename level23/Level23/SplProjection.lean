module
public import Level23.SplIrrep

/-! Any simple subobject projects isomorphically to at least one of
the four slots of the regular decomposition. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Representation
open Representation.IntertwiningMap (fst snd)
variable {m : Parameter} {k : Type} [Field k] [CharZero k]

namespace Proj
variable (W : Sub m k)

def coord : IntertwiningMap W.toRepresentation (regular m k) where
  toLinearMap := (decompose m k).toLinearMap.comp W.toSubmodule.subtype
  isIntertwining' c := LinearMap.ext fun x => decompose_action m k c x.val

def one : IntertwiningMap W.toRepresentation (trivialR k) :=
  (fst k _ _).comp ((fst k _ _).comp (coord W))
def sign : IntertwiningMap W.toRepresentation (alt m k) :=
  (snd k _ _).comp ((fst k _ _).comp (coord W))
def left : IntertwiningMap W.toRepresentation (standard m k) :=
  (fst k _ _).comp ((snd k _ _).comp (coord W))
def right : IntertwiningMap W.toRepresentation (standard m k) :=
  (snd k _ _).comp ((snd k _ _).comp (coord W))

theorem parts (x : W.toSubmodule) :
    decompose m k x.val = ((one W x, sign W x),(left W x,right W x)) := rfl

theorem nonzero (hs : W.toRepresentation.IsIrreducible) :
    one W ≠ 0 ∨ sign W ≠ 0 ∨ left W ≠ 0 ∨ right W ≠ 0 := by
  by_contra! h
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((LineB.Corner.irreducible_iff W).mp hs).1
  apply h0
  apply (decompose m k).injective
  change decompose m k (⟨x,hx⟩ : W.toSubmodule).val = _
  rw [map_zero,parts,h.1,h.2.1,h.2.2.1,h.2.2.2]
  rfl

theorem either (hs : W.toRepresentation.IsIrreducible) :
    Function.Bijective (one W) ∨ Function.Bijective (sign W) ∨
    Function.Bijective (left W) ∨ Function.Bijective (right W) := by
  let : (trivialR k).IsIrreducible := one_simple k _
  let : (alt m k).IsIrreducible := one_simple k _
  let : (standard m k).IsIrreducible := standard_simple m k
  rcases nonzero W hs with h|h|h|h
  · exact .inl ((IsIrreducible.bijective_or_eq_zero _).resolve_right h)
  · exact .inr (.inl ((IsIrreducible.bijective_or_eq_zero _).resolve_right h))
  · exact .inr (.inr (.inl ((IsIrreducible.bijective_or_eq_zero _).resolve_right h)))
  · exact .inr (.inr (.inr ((IsIrreducible.bijective_or_eq_zero _).resolve_right h)))

end Proj

omit [CharZero k] in
theorem different_rank {U V : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    {ρ : Representation k Absolute U} {τ : Representation k Absolute V}
    [ρ.IsIrreducible] [τ.IsIrreducible] (f : IntertwiningMap ρ τ)
    (h : Module.finrank k U ≠ Module.finrank k V) : f = 0 := by
  rcases IsIrreducible.bijective_or_eq_zero f with hb|hb
  · exact (h (f.ofBijective hb).toLinearEquiv.finrank_eq).elim
  exact hb

theorem plane_rank (k : Type) [Field k] :
    Module.finrank k (Plane k) = 2 := by simp [Plane]

end
end Level23.Artin.CubicFamily.Split
