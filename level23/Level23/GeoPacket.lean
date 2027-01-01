module
public import Level23.GeoArtin

/-! The two actual unitary representations and their analytic factors.
The rank-two model permits arbitrary inducing data at every prime.
The rank-one member is the trivial character on the idele class group. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Artin.CubicFamily.Geom
noncomputable section
open Reciprocity Adelic.Uniform ArtinMotive
local notation "Qbar" => AlgebraicClosure ℚ

inductive Packet (m : Parameter)
  | trivial
  | plane (h : System m) (J : Inducing h.datum)

namespace Packet
variable {m : Parameter}

def degree : Packet m → ℕ
  | .trivial => 1
  | .plane _ _ => 2

def conductor : Packet m → ℕ
  | .trivial => 1
  | .plane h _ => Adelic.Uniform.conductor h.datum

def parities : Packet m → ℕ × ℕ
  | .trivial => (1,0)
  | .plane _ _ => (1,1)

def factors : Packet m → Factors
  | .trivial => oneFactors 1
  | .plane _ J => J.factors

def CuspidalUnitary : Packet m → Prop
  | .trivial => (Model.character 1).CuspidalUnitary
  | .plane h J => UnitaryRealization h.datum ∧ ArchMatch h ∧
      (∀ v, h.model.HasModel v (J.left v) (J.right v)) ∧
      (∀ v, ∃ i j : ℕ, Adelic.Principal.HasExponent (J.left v) i ∧
        Adelic.Principal.HasExponent (J.right v) j ∧
        i + j = (Adelic.Uniform.conductor h.datum).factorization (Adelic.prime v))

theorem unitary (π : Packet m) : π.CuspidalUnitary := by
  cases π with
  | trivial => exact Model.constants
  | plane h J => exact ⟨unitary_realization _,match_infinity h,J.smooth,J.exponents⟩

theorem valid (π : Packet m) : π.factors.Valid := by
  cases π with
  | trivial => exact ⟨_,_,one_continues⟩
  | plane h J => exact ⟨_,_,h.automorphic_continues J⟩

def Lfun (π : Packet m) : ℂ → ℂ := π.factors.ordinary π.valid
def completed (π : Packet m) : ℂ → ℂ := π.factors.completed π.valid

theorem trivial_factors : (trivial (m := m)).factors = lineM :=
  congrArg₂ Factors.mk (funext one_poly) (funext fun s => (line_scale s).symm)

theorem trivial_values :
    (trivial (m := m)).Lfun = normal riemannZeta ∧
    (trivial (m := m)).completed = normal completedRiemannZeta :=
  (oneFactors 1).values (trivial (m := m)).valid one_continues

theorem plane_values (h : System m) (J : Inducing h.datum) :
    (plane h J).Lfun = ordinary m (disc m) (level m) ∧
    (plane h J).completed = complete m (disc m) (level m) := by
  have he := J.factors.values (plane h J).valid (h.automorphic_continues J)
  rw [normal_entire h.analytic.ordinary_holo,normal_entire h.analytic.complete_holo] at he
  exact he

theorem equal_degree (π π' : Packet m) (he : π.degree = π'.degree) :
    π.factors = π'.factors ∧ π.Lfun = π'.Lfun ∧ π.completed = π'.completed := by
  cases π <;> cases π' <;> simp only [degree] at he
  · exact ⟨rfl,rfl,rfl⟩
  · contradiction
  · contradiction
  rename_i h J h' J'
  exact ⟨J.independent J', (plane_values h J).1.trans (plane_values h' J').1.symm,
    (plane_values h J).2.trans (plane_values h' J').2.symm⟩

end Packet

variable {m : Parameter}

/-- Realizations in every characteristic-zero coefficient extension
of the algebraic numbers. -/
theorem extended_simple (W : Subobject m) (P : Projector m) (hP : Corresponds m W P)
    {k : Type} [Field k] [CharZero k] (ι : Qbar →+* k) :
    (changeCoeffs W ι).toRepresentation.IsIrreducible ∧
      Module.finrank k (changeCoeffs W ι).toSubmodule = Module.finrank Qbar W.toSubmodule := by
  obtain ⟨e⟩ := geometric_extension m W ι P hP
  obtain ⟨f⟩ := hP.equiv
  exact ⟨(CubicProjector.equiv_simple e).mpr (hP.simple k),
    e.toLinearEquiv.finrank_eq.trans
      ((simple_rank m P k (hP.simple Qbar)).trans f.toLinearEquiv.finrank_eq.symm)⟩

/-- This predicate computes Euler data from the action on the complex
span of the original W, using its unique action of the finite quotient. -/
def Realization (W : Subobject m) (M : Factors) (π : Packet m) (ι : Qbar →+* ℂ) : Prop :=
  ∃! R : Representation ℂ Gal(L m/ℚ) (changeCoeffs W ι).toSubmodule,
    (changeCoeffs W ι).toRepresentation = R.comp (restrict m) ∧
    ArithmeticData R M π.conductor π.parities.1 π.parities.2

structure Match (W : Subobject m) (P : Projector m) (M : Factors) (π : Packet m) : Prop where
  projector : Corresponds m W P
  rank : Module.finrank Qbar W.toSubmodule = π.degree
  simple : ∀ (k : Type) [Field k] [CharZero k] (ι : Qbar →+* k),
    (changeCoeffs W ι).toRepresentation.IsIrreducible ∧
      Module.finrank k (changeCoeffs W ι).toSubmodule = π.degree
  arithmetic : ∀ ι : Qbar →+* ℂ, Realization W M π ι
  automorphic : π.CuspidalUnitary
  finite : ∀ p, M.poly p = π.factors.poly p
  infinity : ∀ s, M.scale s = π.factors.scale s
  valid : M.Valid
  ordinary : ∀ h : M.Valid, M.ordinary h = π.Lfun
  completed : ∀ h : M.Valid, M.completed h = π.completed

theorem match_of_factors {W : Subobject m} {P : Projector m} {M : Factors} {π : Packet m}
    (hP : Corresponds m W P) (hr : Module.finrank Qbar W.toSubmodule = π.degree)
    (ha : ∀ ι : Qbar →+* ℂ, Realization W M π ι) (he : M = π.factors) :
    Match W P M π := by
  subst M
  refine ⟨hP,hr,?_,ha,π.unitary,fun _ => rfl,fun _ => rfl,π.valid,fun _ => rfl,fun _ => rfl⟩
  intro k _ _ ι
  obtain ⟨hs,hd⟩ := extended_simple W P hP ι
  exact ⟨hs,hd.trans hr⟩

theorem line_match {W : Subobject m} {P : Projector m} (hP : Corresponds m W P)
    (hr : Module.finrank Qbar W.toSubmodule = 1)
    (e : (realized m P ℂ).toRepresentation.Equiv (Representation.trivial ℂ Absolute ℂ)) :
    Match W P lineM .trivial := by
  refine match_of_factors hP hr ?_ Packet.trivial_factors.symm
  intro ι
  obtain ⟨f⟩ := geometric_extension m W ι P hP
  exact descended_data (f.trans e) (arithmetic_line m)

theorem plane_match {W : Subobject m} {P : Projector m} (hP : Corresponds m W P)
    (hr : Module.finrank Qbar W.toSubmodule = 2)
    (e : (realized m P ℂ).toRepresentation.Equiv ((rep m).comp (restrict m)))
    (h : System m) (J : Inducing h.datum) :
    Match W P (galoisFactors m) (.plane h J) := by
  refine match_of_factors hP hr ?_ (h.artin_factors J)
  intro ι
  obtain ⟨f⟩ := geometric_extension m W ι P hP
  have hd : ArithmeticData (rep m) (galoisFactors m) (Packet.plane h J).conductor 1 1 := by
    rw [Packet.conductor,conductor_eq]
    exact arithmetic_plane m
  exact descended_data (f.trans e) hd

end
end Level23.Artin.CubicFamily.Geom
