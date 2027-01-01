import Level23.EmbeddedInductor
import HAProof

/-!
# Realization of finite inducing characters by class field theory

The CFT terms are ported from the HeckeArtin export. The coefficient field
and group model are those used there. The input is an arbitrary finite
Galois extension of ℚ and any subfield, with the original complex character.
-/

open NumberField
namespace Level23.Inductor
noncomputable section

theorem reciprocity : HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity :=
  @HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Full.toReciprocity HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory

abbrev Hecke (F : Type) [Field F] [NumberField F] := HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke F
abbrev GalChar (F : IntermediateField ℚ ℂ) := HA34.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar F
abbrev Match {F : IntermediateField ℚ ℂ} [NumberField F] := @HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Match F _

local instance : Group HA34.OAI.NumberTheory.Transcendence.GQ := inferInstanceAs (Group A)
local instance : TopologicalSpace HA34.OAI.NumberTheory.Transcendence.GQ := inferInstanceAs (TopologicalSpace A)
local instance : IsTopologicalGroup HA34.OAI.NumberTheory.Transcendence.GQ := inferInstanceAs (IsTopologicalGroup A)
local instance (K : Type) [Field K] [NumberField K] (v : HA34.OAI.NumberTheory.Transcendence.Arith.Place K) :
    NormedField (HA34.OAI.NumberTheory.Transcendence.Arith.Place.Completion v) := HA34.OAI.NumberTheory.Transcendence.Arith.Place.instNormedFieldCompletion v
local instance (K : Type) [Field K] [NumberField K] :
    CommGroup (HA34.OAI.NumberTheory.Transcendence.Arith.Idele K) := by unfold HA34.OAI.NumberTheory.Transcendence.Arith.Idele; infer_instance
local instance (K : Type) [Field K] [NumberField K] :
    TopologicalSpace (HA34.OAI.NumberTheory.Transcendence.Arith.Idele K) := by unfold HA34.OAI.NumberTheory.Transcendence.Arith.Idele; infer_instance
local instance (K : Type) [Field K] [NumberField K] :
    IsTopologicalGroup (HA34.OAI.NumberTheory.Transcendence.Arith.Idele K) := by
  let _ : Fact (∀ v : HA34.OAI.NumberTheory.Transcendence.Arith.Place K, IsOpen (HA34.OAI.NumberTheory.Transcendence.Arith.Place.subgroup v : Set (HA34.OAI.NumberTheory.Transcendence.Arith.Place.Completion v)ˣ)) :=
    ⟨fun v => HA34.OAI.NumberTheory.Transcendence.Arith.Place.isOpen_subgroup v⟩
  unfold HA34.OAI.NumberTheory.Transcendence.Arith.Idele
  infer_instance

local instance {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] :
    CommGroup (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char U) := HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instCommGroup
local instance {K : Type} [Field K] [NumberField K] :
    CommGroup (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke K) := HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instCommGroup

section Order

theorem order_char {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    (c : HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char U) : orderOf c = orderOf (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toMonoidHom c) := by
  rw [orderOf_eq_orderOf_iff]
  intro n
  constructor
  · intro hn
    apply MonoidHom.ext
    intro g
    rw [MonoidHom.pow_apply]
    have h := HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply c n g
    rw [hn] at h
    exact h.symm
  · intro hn
    apply HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ext
    intro g
    rw [HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply]
    have h := DFunLike.congr_fun hn g
    rw [MonoidHom.pow_apply] at h
    exact h

theorem same_order {F : IntermediateField ℚ ℂ} [NumberField F]
    {χ : GalChar F} {ψ : Hecke F} (h : Match χ ψ) :
    orderOf (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toMonoidHom (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.toChar ψ)) =
    orderOf (@HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toMonoidHom ((F.comap B.val).fixingSubgroup) _ _ χ) := by
  let recF := @HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.atField reciprocity F _
  let c : HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char ((F.comap B.val).fixingSubgroup) := χ
  refine (order_char (U := HA34.OAI.NumberTheory.Transcendence.Arith.Idele F) (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.toChar ψ)).symm.trans ?_
  refine (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar ψ).trans ?_
  refine Eq.trans ?_ (order_char c)
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  have hp := HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Match.pow h n
  constructor
  · intro hn
    have hs : Match (c ^ n) 1 := hn ▸ (show Match (c ^ n) (ψ ^ n) from hp)
    exact HA34.OAI.NumberTheory.Transcendence.Arith.CFT.ReciprocityAt.unique_left recF hs HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Match.one
  · intro hn
    have hs : Match (1 : HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char ((F.comap B.val).fixingSubgroup)) (ψ ^ n) := hn ▸ (show Match (c ^ n) (ψ ^ n) from hp)
    exact HA34.OAI.NumberTheory.Transcendence.Arith.CFT.ReciprocityAt.unique_right recF hs HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Match.one

end Order

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (E : IntermediateField ℚ L) (χ : E.fixingSubgroup →* ℂ)

def galois : GalChar (base E) :=
  @HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mk (subgroup E) _ _ (inflate E χ) (inflate_open E χ)

def realized : Hecke (base E) :=
  (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.ReciprocityAt.exists_match
    (@HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.atField reciprocity (base E) _) (galois E χ)).choose

theorem corresponds : Match (galois E χ) (realized E χ) :=
  (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.ReciprocityAt.exists_match
    (@HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.atField reciprocity (base E) _) (galois E χ)).choose_spec

theorem unique (ψ : Hecke (base E)) (h : Match (galois E χ) ψ) :
    ψ = realized E χ := HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Match.eq_right h (corresponds E χ)

theorem order_realized :
    orderOf (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toMonoidHom (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.toChar (realized E χ))) = orderOf χ :=
  (same_order (corresponds E χ)).trans (inflate_order E χ)

theorem euler (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (base E))) :
    HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler (realized E χ) v = HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime (galois E χ) v :=
  @HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Match.euler_eq_atPrime reciprocity _ _ _ _ (corresponds E χ) v

theorem unramified_iff (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (base E))) :
    HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.Unramified (realized E χ) v ↔ HA34.OAI.NumberTheory.Transcendence.Arith.inertiaGroup v ≤ (inflate E χ).ker :=
  (@HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Match.isUnramified_iff reciprocity _ _ _ _ (corresponds E χ) v).symm

theorem local_info {p : ℕ} [Fact p.Prime] (ι : B →+* PadicAlgCl p) :
    HA34.OAI.NumberTheory.Transcendence.Arith.CFT.LocalInfo (galois E χ) (realized E χ) ι :=
  @HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Match.localInfo _ _ _ _ reciprocity (corresponds E χ) p _ ι

end
end Level23.Inductor
