module
public import Level23.CellArtExponent

/-! All ℓ-adic realizations of a finite-quotient projector, with a
common Tate twist, compute a single Euler polynomial over the original
coefficient field. This includes primes ramified in the quotient. -/
@[expose] public section
open NumberField Level23.Artin Module Polynomial
open scoped Classical
namespace Level23.LineB.Tate
noncomputable section

open Corner
local notation "Qbar" => AlgebraicClosure ℚ

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Qbar]
  {Y k : Type*} [Field k] [NumberField k]
  [Fintype Y] [DecidableEq Y] {σ : Gal(F/ℚ) →* Equiv.Perm Y}
  (P : Piece σ k) (j : ℕ)

def eulerPolynomial (p : Nat.Primes) : k[X] :=
  (P.localEuler p).comp (C ((p.val : k)^j) * X)

abbrev adic (ℓ : ℕ) [Fact ℓ.Prime] (ι : k →+* AlgebraicClosure ℚ_[ℓ]) :=
  realization ℓ j (padicMap ℓ) F (P.extend ι).rep

def AtAbsolutePrime (p : Nat.Primes) (D : k[X]) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], p.val ≠ ℓ →
    ∀ (ι : k →+* AlgebraicClosure ℚ_[ℓ]) (Q : Ideal (𝓞 Qbar)) [Q.IsPrime]
      [Q.LiesOver (Ideal.span {(p.val : ℤ)})] (g : Absolute), IsArithFrobAt ℤ g Q →
    ∃ ht : ∀ x ∈ Local.inv (adic F P j ℓ ι) (Q.inertia Absolute),
      adic F P j ℓ ι g x ∈ Local.inv (adic F P j ℓ ι) (Q.inertia Absolute),
      Local.factor (adic F P j ℓ ι) (Q.inertia Absolute) g ht = D.map ι

theorem at_absolute (p : Nat.Primes) :
    AtAbsolutePrime F P j p (eulerPolynomial F P j p) := by
  intro ℓ _ hne ι Q _ _ g hg
  have : Fact p.val.Prime := ⟨p.property⟩
  have : (Q.under (𝓞 F)).IsMaximal := maximal_under F Q p.val
  have : (Q.under (𝓞 F)).LiesOver (Ideal.span {(p.val : ℤ)}) :=
    Ideal.LiesOver.tower_bot Q _ _
  obtain ⟨hs,he⟩ := P.all_lifts ι p (Q.under (𝓞 F)) _ (descend_frob F Q hg)
  obtain ⟨ht,hh⟩ := absolute_factor ℓ j (padicMap ℓ) F (P.extend ι).rep Q hne hg hs
  refine ⟨ht,hh.trans ?_⟩
  rw [he,eulerPolynomial,Polynomial.map_comp,Polynomial.map_mul,map_C,map_X,map_pow ι,map_natCast ι]

theorem auxiliary (p : ℕ) : ∃ ℓ : ℕ, ℓ.Prime ∧ p ≠ ℓ := by
  obtain ⟨ℓ,hl,hℓ⟩ := Nat.exists_infinite_primes (p+1)
  exact ⟨ℓ,hℓ,(Nat.lt_of_succ_le hl).ne⟩

theorem euler_unique (p : Nat.Primes) :
    ∃! D : k[X], AtAbsolutePrime F P j p D := by
  refine ⟨_,at_absolute F P j p,?_⟩
  intro D hD
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ℓ,hℓ,hne⟩ := auxiliary p.val
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let ι := (IsAlgClosed.lift : k →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ]).toRingHom
  have : (Ideal.span {(p.val : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime
    (Nat.prime_iff_prime_int.mp p.property)
  obtain ⟨⟨Q,hQ,hp⟩⟩ := (Ideal.span {(p.val : ℤ)}).nonempty_primesOver (S := 𝓞 Qbar)
  obtain ⟨g,hg⟩ := frob_exists Q p.val
  obtain ⟨_,he⟩ := hD ℓ hne ι Q g hg
  obtain ⟨_,he'⟩ := at_absolute F P j p ℓ hne ι Q g hg
  exact Polynomial.map_injective ι ι.injective (he.symm.trans he')

def HasConductor (N : ℕ) : Prop :=
  N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime], p ≠ ℓ →
    ∀ (ι : k →+* AlgebraicClosure ℚ_[ℓ]) (Q : Ideal (𝓞 Qbar)) [Q.IsPrime]
      [Q.LiesOver (Ideal.span {(p : ℤ)})],
      (Function.support (swanAt F (adic F P j ℓ ι) Q)).Finite ∧
        (N.factorization p : ℚ) = exponentAt F (adic F P j ℓ ι) Q

theorem conductor_equiv (u : k →+* ℂ) (N : ℕ) :
    HasConductor F P j N ↔ IsArtinConductor (P.extend u).rep N := by
  rw [P.conductor_iff]
  constructor
  · intro hn
    refine ⟨hn.1,?_⟩
    intro p _ W _ _
    obtain ⟨ℓ,hℓ,hne⟩ := auxiliary p
    have : Fact ℓ.Prime := ⟨hℓ⟩
    let ι := (IsAlgClosed.lift : k →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ]).toRingHom
    obtain ⟨Q,hQ,he⟩ := prime_over F W
    have : Q.LiesOver W := ⟨he.symm⟩
    have : Q.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans Q W _
    rw [← he,← exponent_twist F Q ℓ j (padicMap ℓ) P ι hne]
    exact (hn.2 p ℓ hne ι Q).2
  intro hn
  refine ⟨hn.1,?_⟩
  intro p _ ℓ _ hne ι Q _ _
  have : (Q.under (𝓞 F)).IsMaximal := maximal_under F Q p
  have : (Q.under (𝓞 F)).LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.tower_bot Q _ _
  unfold adic
  rw [swan_twist F Q ℓ j (padicMap ℓ) P ι hne,exponent_twist F Q ℓ j (padicMap ℓ) P ι hne]
  exact ⟨P.finite_support _,hn.2 p _⟩

end
end Level23.LineB.Tate
