module
public import Level23.HZeroCusp
public import Level23.HZeroLine
public import Level23.HZeroPlane

/-! The two concrete unitary models used below. Their Euler data are
computed from the inducing characters, with no motivic input in the
criterion for occurrence in the cuspidal spectrum. -/
@[expose] public section
open NumberField MeasureTheory
namespace Level23.Reciprocity
noncomputable section
open Adelic Adelic.Automorphic Adelic.Principal

local instance instPrimeHZeroModels (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

/-- GL₂ is realized on the closed Petersson subrepresentation of cuspidal
L². Its finite components are the specified smooth principal series. -/
structure TwoAutomorphic (P : Family) (σ : Place → Bool) : Prop where
  irreducible : petersson.Irreducible
  nonzero : petersson.vector ≠ 0
  continuous : Continuous (fun t : G A × petersson.H => petersson.π t.1 t.2)
  regular : Continuous (fun t : G A × cuspL2 => cuspAction t.1 t.2)
  closed : IsClosed (Set.range cuspEmbedding)
  occurrence : ∃! T : petersson.H →ₗᵢ[ℂ] cuspL2,
    ((T petersson.vector).val : G A → ℂ) =ᵐ[volume23] lift ∧
    ∀ g v, T (petersson.π g v) = cuspAction g (T v)
  embedding : ∀ g v, cuspEmbedding (petersson.π g v) = cuspAction g (cuspEmbedding v)
  finite : ∀ v, Matches ((P v).ordered (σ v)).1 ((P v).ordered (σ v)).2
  exponent : ∀ v, ∃ i j : ℕ, HasExponent ((P v).ordered (σ v)).1 i ∧
    HasExponent ((P v).ordered (σ v)).2 j ∧ i + j = Nat.factorization 23 (prime v)
  realModel : ∀ g v, toSzego (petersson.localReal g v) = infinityAction g (toSzego v)
  realTypes : Function.Injective extremal ∧
    ∀ w x, infinityAction (componentMap w) (extremal x) = extremal (WReal.parameter w x) ∧
      WReal.parameter w (WReal.parityBasis x) =
        WReal.parityBasis (fun i => (WReal.sign w)^WReal.exponent i * x i)
  tensor : ∃! T : Global.Full P ≃ₗᵢ[ℂ] petersson.H,
    (∀ g x, T (Global.action P g x) = petersson.π g (T x)) ∧
    T (Global.pure P (Global.reference P)) = Tensor.scalar • petersson.vector

theorem two_automorphic (P : Family) (σ : Place → Bool) : TwoAutomorphic P σ where
  irreducible := hilbert_irreducible
  nonzero := petersson.vector_ne_zero
  continuous := petersson.joint
  regular := cusp_joint
  closed := cuspEmbedding_closed
  occurrence := cusp_occurrence
  embedding := cusp_equivariant
  finite v := (P v).both_orders (σ v)
  exponent := two_conductor P σ
  realModel := toSzego_intertwines
  realTypes := ⟨extremal_injective,fun w x => ⟨extremal_parameter w x,WReal.parity_action w x⟩⟩
  tensor := ⟨Global.assemble P,⟨Global.intertwines P,Global.assemble_reference P⟩,
    fun T h => Global.assemble_unique P T h.1 h.2⟩

/-- A model is an actual character of the idele class group or the
Petersson representation with all its local induction data. -/
inductive Model where
  | character (χ : HeckeChar)
  | petersson23 (P : Family) (σ : Place → Bool)

namespace Model

def degree : Model → ℕ
  | .character _ => 1
  | .petersson23 _ _ => 2

def factors : Model → Factors
  | .character χ => oneFactors χ
  | .petersson23 P σ => twoFactors P σ

def CuspidalUnitary : Model → Prop
  | .character χ => OneAutomorphic χ ∧ (∀ v, HasExponent (atPrime χ v) 0) ∧
      (∀ r, atReal χ r = 1)
  | .petersson23 P σ => TwoAutomorphic P σ

theorem constants : (character 1).CuspidalUnitary :=
  ⟨one_automorphic,one_exponent,one_arch⟩

end Model

/-- An arithmetic realization uses the finite quotient, all inertia
determinants, the lower-numbering conductor, and conjugation parities. -/
inductive Realizes {V : Type} [AddCommGroup V] [Module ℂ V]
    (R : Representation ℂ Artin.Absolute V) (D : Factors) : Prop where
  | descend {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (S : Representation ℂ Artin.G W) {N a b : ℕ}
      (e : R.Equiv (S.comp Artin.restriction)) (data : ArtinData S D N a b)

end
end Level23.Reciprocity
