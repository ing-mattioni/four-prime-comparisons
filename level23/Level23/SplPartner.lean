module
public import Level23.SplOmega
public import Level23.SplProjector

/-! The two GL₁ characters and the single GL₂ representation. The
automorphic representation assigned to a plane ignores the choice
of multiplicity line and the embedding of the coefficient field. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Reciprocity Adelic.Uniform

inductive Partner (m : Parameter)
  | inherited (π : Geom.Packet m)
  | quadratic (h : System m)

namespace Partner
variable {m : Parameter}

def degree : Partner m → ℕ
  | .inherited π => π.degree
  | .quadratic _ => 1

def conductor : Partner m → ℕ
  | .inherited π => π.conductor
  | .quadratic h => h.datum.heckeConductor

def parities : Partner m → ℕ × ℕ
  | .inherited π => π.parities
  | .quadratic _ => (0,1)

def factors : Partner m → Factors
  | .inherited π => π.factors
  | .quadratic h => h.datum.omegaFactors

def CuspidalUnitary : Partner m → Prop
  | .inherited π => π.CuspidalUnitary
  | .quadratic h => OneAutomorphic h.datum.ω ∧ orderOf h.datum.ω = 2 ∧
      atReal h.datum.ω (-1) = -1 ∧
      Datum.HasHeckeConductor h.datum.ω h.datum.heckeConductor ∧
      (∀ n, Datum.HasHeckeConductor h.datum.ω n → n = h.datum.heckeConductor)

theorem unitary (π : Partner m) : π.CuspidalUnitary := by
  cases π with
  | inherited π => exact π.unitary
  | quadratic h =>
    exact ⟨h.datum.one_dimensional,h.datum.props.order,h.datum.props.sign,
      h.datum.omega_conductor.choose_spec⟩

theorem valid (π : Partner m) : π.factors.Valid := by
  cases π with
  | inherited π => exact π.valid
  | quadratic h => exact ⟨_,_,omega_continues h⟩

def Lfun (π : Partner m) := π.factors.ordinary π.valid
def completed (π : Partner m) := π.factors.completed π.valid

theorem quadratic_values (h : System m) :
    (quadratic h).Lfun = signL m ∧ (quadratic h).completed = signCompleted m :=
  omega_values h (quadratic h).valid

end Partner

variable {m : Parameter} {k K : Type} (h : System m) (J : Inducing h.datum)

def partner : Shape k → Partner m
  | .constants => .inherited .trivial
  | .alternating => .quadratic h
  | .plane _ => .inherited (.plane h J)

def artinFactors (m : Parameter) : Shape k → Factors
  | .constants => lineM
  | .alternating => signFactors m
  | .plane _ => galoisFactors m

theorem factors_eq (d : Shape k) : artinFactors m d = (partner h J d).factors := by
  cases d with
  | constants => exact (Geom.Packet.trivial_factors (m := m)).symm
  | alternating => exact (omega_factors h).symm
  | plane _ => exact h.artin_factors J

theorem same_degree (d : Shape k) : d.degree = (partner h J d).degree := by
  cases d <;> rfl

theorem same_partner [Field k] [Field K] (ι : k →+* K) (d : Shape k) :
    partner h J (d.extend ι) = partner h J d := by cases d <;> rfl

theorem independent (J' : Inducing h.datum) (d : Shape k) :
    (partner h J d).factors = (partner h J' d).factors ∧
    (partner h J d).Lfun = (partner h J' d).Lfun ∧
    (partner h J d).completed = (partner h J' d).completed := by
  cases d with
  | constants | alternating => exact ⟨rfl,rfl,rfl⟩
  | plane _ => exact (Geom.Packet.plane h J).equal_degree (.plane h J') rfl

end
end Level23.Artin.CubicFamily.Split
