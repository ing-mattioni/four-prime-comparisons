module
public import Level23.CubicIndUnramified
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! Transport to the algebraic closure inside ℂ, with the original finite character. -/
@[expose] public section
open IntermediateField NumberField
namespace Level23.Inductor
noncomputable section

abbrev B := algebraicClosure ℚ ℂ
abbrev A := Gal(B/ℚ)
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (E : IntermediateField ℚ L)

def emb (L : Type) [Field L] [NumberField L] : L →ₐ[ℚ] B := by
  letI : IsAlgClosed B := IsAlgClosure.isAlgClosed ℚ
  exact IsAlgClosed.lift
local instance : Algebra L B := (emb L).toAlgebra
def inj : E →ₐ[ℚ] B := (emb L).comp E.val
def place : E →ₐ[ℚ] ℂ := B.val.comp (inj E)
def base : IntermediateField ℚ ℂ := (place E).fieldRange
def equivalence : E ≃ₐ[ℚ] base E := (place E).equivFieldRange
instance base_nf : NumberField (base E) := by
  exact { to_finiteDimensional := Module.Finite.equiv (equivalence E).toLinearEquiv }

abbrev subgroup : Subgroup A := ((base E).comap B.val).fixingSubgroup
def res (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : A →* Gal(L/ℚ) :=
  AlgEquiv.restrictNormalHom L

theorem fix_iff (g : A) : g ∈ subgroup E ↔ res L g ∈ E.fixingSubgroup := by
  rw [subgroup, IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    apply (emb L).injective
    refine (AlgEquiv.restrictNormal_commutes g L x).trans ?_
    exact h (emb L x) ⟨⟨x,hx⟩, rfl⟩
  · rintro h y ⟨x, hx⟩
    have eq : emb L x.val = y := Subtype.ext hx
    rw [← eq, ← show emb L ((res L g) x.val) = g (emb L x.val) from
      AlgEquiv.restrictNormal_commutes g L x.val, h x x.property]

def restrict : subgroup E →* E.fixingSubgroup :=
  ((res L).comp (subgroup E).subtype).codRestrict E.fixingSubgroup
    (fun g => (fix_iff E g.val).mp g.property)

theorem onto : Function.Surjective (restrict E) := by
  intro h
  obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L) B h.val
  change res L g = h.val at hg
  exact ⟨⟨g,(fix_iff E g).mpr (hg.symm ▸ h.property)⟩, Subtype.ext hg⟩

theorem open_kernel : IsOpen ((restrict E).ker : Set (subgroup E)) := by
  have hc : Continuous (res L) := by
    apply continuous_of_continuousAt_one (res L)
    apply continuousAt_def.mpr
    intro N hN
    rw [map_one] at hN
    rw [krullTopology_mem_nhds_one_iff]
    refine ⟨(emb L).fieldRange, Module.Finite.equiv (emb L).equivFieldRange.toLinearEquiv, ?_⟩
    intro g hg
    have he : res L g = 1 := by
      apply AlgEquiv.ext
      intro x
      apply (emb L).injective
      exact (AlgEquiv.restrictNormal_commutes g L x).trans (hg ⟨emb L x,x,rfl⟩)
    change res L g ∈ N
    rw [he]
    exact mem_of_mem_nhds hN
  have he : ((restrict E).ker : Set (subgroup E)) =
      (fun g : subgroup E => res L g.val) ⁻¹' ({1} : Set Gal(L/ℚ)) := by
    ext g
    exact Subtype.ext_iff
  rw [he]
  exact (isOpen_discrete _).preimage (hc.comp continuous_subtype_val)

variable (χ : E.fixingSubgroup →* ℂ)

omit [IsGalois ℚ L] in
theorem algebraic (x : E.fixingSubgroup) : χ x ∈ B := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := Nat.card E.fixingSubgroup) Nat.card_pos
  rw [← map_pow, pow_card_eq_one', map_one]
  exact isAlgebraic_one

def inflate : subgroup E →* B where
  toFun g := ⟨χ (restrict E g),algebraic E χ _⟩
  map_mul' x y := Subtype.ext (by
    change χ (restrict E (x*y)) = χ (restrict E x) * χ (restrict E y)
    rw [map_mul,map_mul])
  map_one' := Subtype.ext (by change χ (restrict E 1) = 1; rw [map_one,map_one])

theorem inflate_open : IsOpen ((inflate E χ).ker : Set (subgroup E)) := by
  apply Subgroup.isOpen_mono _ (open_kernel E)
  intro x hx
  apply Subtype.ext
  change χ (restrict E x) = 1
  rw [show restrict E x = 1 from hx, map_one]

theorem inflate_order : orderOf (inflate E χ) = orderOf χ := by
  rw [orderOf_eq_orderOf_iff]
  intro n
  constructor
  · intro h
    apply MonoidHom.ext
    intro x
    obtain ⟨g, rfl⟩ := onto E x
    have h' := DFunLike.congr_fun h g
    rw [MonoidHom.pow_apply] at h'
    rw [MonoidHom.pow_apply]
    have h'' := congrArg B.val h'
    rw [map_pow] at h''
    exact h''
  · intro h
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    rw [MonoidHom.pow_apply]
    change χ (restrict E g) ^ n = 1
    rw [← MonoidHom.pow_apply, h]
    rfl

end
end Level23.Inductor
