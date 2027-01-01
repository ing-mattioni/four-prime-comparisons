module
public import Level23.CellConductor

/-! A single automorphic form for the entire tower of cyclotomic powers
attached to a simple representation of one splitting quotient. -/
@[expose] public section
open NumberField Module
open scoped Classical TensorProduct ComplexConjugate
namespace Level23.Cell
noncomputable section
open ArtinMotive Artin Artin.CubicFamily Artin.CubicFamily.Split ArtinExtension Reciprocity LineB LineB.Tate

local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {M : Factors} {π : Partner m} {d : Kind} (ρ : Representation k Absolute V)

/-- The input field may itself be ℓ-adic. -/
structure TwistMatch (d : Kind) (M : Factors) (π : Partner m) (ℓ j : ℕ) : Prop where
  simple : ρ.IsIrreducible
  finite : FiniteDimensional k V
  rank : finrank k V = π.degree
  comparison : GlobalData π j (tate M j)
  conductor : ConductorAt ρ m ℓ π.conductor
  local_factors : letI := finite
    ∀ σ : k →+* ℂ, LocalMatch ρ σ ℓ (tate M j)
  conjugation : ∀ (v : Qbar →ₐ[ℚ] ℂ) (c : Absolute), (∀ x, v (c x) = conj (v x)) →
    LinearMap.trace k V (ρ c) = (-1 : k)^j * d.value

theorem twisted (a : AllWeights ρ d M π) (ℓ j : ℕ) [Fact ℓ.Prime]
    (i : ℤ_[ℓ] →+* k) (σ : k →+* ℂ) :
    TwistMatch (cyclotomic ρ ℓ j i) d M π ℓ j := by
  obtain ⟨e⟩ := a.artin.model
  exact ⟨(cyclotomic_simple ρ ℓ j i).mpr
      ((CubicProjector.equiv_simple e).mpr (locus_simple m _)),
    a.artin.finite,a.artin.rank,a.global j,conductor_data ρ a.artin ℓ j i σ,
    absolute_match ρ a.artin ℓ j i,conjugation ρ a.artin ℓ j i⟩

structure Tower (d : Kind) (M : Factors) (π : Partner m) : Prop where
  all : AllWeights ρ d M π
  compatible : AdicSystem ρ M
  adic : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (v : k →+* PadicAlgCl ℓ), letI := v.toAlgebra
    ∀ j : ℕ, TwistMatch (cyclotomic (extend (PadicAlgCl ℓ) ρ) ℓ j (padicMap ℓ)) d M π ℓ j
  unique_conductor : ∀ (j N : ℕ), (∀ (ℓ : ℕ) [Fact ℓ.Prime] (v : k →+* PadicAlgCl ℓ),
    letI := v.toAlgebra
    ConductorAt (cyclotomic (extend (PadicAlgCl ℓ) ρ) ℓ j (padicMap ℓ)) m ℓ N) ↔ N = π.conductor

theorem tower [Algebra.IsAlgebraic ℚ k] (a : Corresponds ρ d M π) : Tower ρ d M π := by
  have ha := adic_system ρ a
  have ht (ℓ : ℕ) [Fact ℓ.Prime] (v : k →+* PadicAlgCl ℓ) :
      letI := v.toAlgebra
      ∀ j : ℕ, TwistMatch (cyclotomic (extend (PadicAlgCl ℓ) ρ) ℓ j (padicMap ℓ)) d M π ℓ j := by
    let _ := v.toAlgebra
    obtain ⟨σ⟩ := (ha ℓ).2.1
    exact fun j => twisted _ (all_weights _ (extend_corresponds ρ a _ v)) ℓ j (padicMap ℓ) σ.toRingHom
  refine ⟨all_weights ρ a,ha,ht,?_⟩
  intro j N
  constructor
  · intro hn
    obtain ⟨v⟩ := (ha 2).1
    apply Nat.factorization_inj (hn 2 v).1 (ht 2 v j).conductor.1
    ext p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨l,hl,hne⟩ := auxiliary p
      have : Fact l.Prime := ⟨hl⟩
      obtain ⟨w⟩ := (ha l).1
      have : (Ideal.span {(p : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime
        (Nat.prime_iff_prime_int.mp hp)
      obtain ⟨⟨Q,hQ,hpQ⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 Qbar)
      exact Nat.cast_injective (R := ℚ)
        (((hn l w).2 p hne Q).2.trans (((ht l w j).conductor.2 p hne Q).2.symm))
    simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · rintro rfl ℓ _ v
    exact (ht ℓ v j).conductor

end
end Level23.Cell
