module
public import Level23.Rank127Conductor
public import Level23.Rank127Analytic
public import Level23.CellAdic

/-! A common polynomial and exponent at all primes, with actual arithmetic
Frobenius lifts and absolute inertia. The embeddings at infinity and at
ℓ can be chosen independently, before the comparison isomorphism. -/
@[expose] public section
open NumberField Module Polynomial Level23.Artin Level23.Reciprocity Level23.Cell
open scoped Classical ComplexConjugate
namespace Level23.LineB.Rank127
noncomputable section

open Corner Tate
local notation "Qbar" => AlgebraicClosure ℚ

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
  {Y k : Type} [Field k] [NumberField k]
  [Fintype Y] [DecidableEq Y] {σ : Gal(F/ℚ) →* Equiv.Perm Y}
  (P : Piece σ k)

structure Parities (a b : ℕ) : Prop where
  rank : a + b = P.degree
  arch : ∀ u : F →ₐ[ℚ] ℂ, ∃ d : Gal(F/ℚ), (∀ x, u (d x) = conj (u x)) ∧
    ∀ (K : Type) [Field K] [CharZero K] (ι : k →+* K),
      ((P.extend ι).rep d).charpoly = (X-1)^a * (X+1)^b

theorem parities_exist : ∃ a b, Parities F P a b := by
  obtain ⟨a,b,hd,ha⟩ := P.all_parities
  exact ⟨a,b,hd,ha⟩

def factors (u : k →+* ℂ) (a b : ℕ) (j : ℕ) : Factors where
  poly p := (eulerPolynomial F P j p).map u
  scale s := scale (conductor (valuation F P)) a b (s - j)

theorem factors_eq (u : k →+* ℂ) (a b j : ℕ) :
    factors F P u a b j =
      tate ⟨fun p => (P.localEuler p).map u,scale (conductor (valuation F P)) a b⟩ j := by
  unfold factors tate
  congr 1
  funext p
  rw [eulerPolynomial,Polynomial.map_comp,Polynomial.map_mul,map_C,map_X,map_pow u,map_natCast u]

variable [Algebra F Qbar]

omit [NumberField k] in
theorem parities_twist {a b : ℕ} (h : Parities F P a b)
    (v : Qbar →ₐ[ℚ] ℂ) (c : Absolute) (hc : ∀ x, v (c x) = conj (v x))
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : k →+* PadicAlgCl ℓ) (j : ℕ) :
    (adic F P j ℓ ι c).charpoly.reverse =
      (1 - C ((-1)^j) * X)^a * (1 + C ((-1)^j) * X)^b := by
  let u := v.comp (IsScalarTower.toAlgHom ℚ F Qbar)
  obtain ⟨t,ht,he⟩ := h.arch u
  have hr : restriction F Qbar c = t := by
    apply AlgEquiv.ext
    intro x
    apply u.injective
    exact (congrArg v (AlgEquiv.restrictNormal_commutes c F x)).trans ((hc _).trans (ht x).symm)
  change (power ℓ j (padicMap ℓ) c • (P.extend ι).rep (restriction F Qbar c)).charpoly.reverse = _
  rw [hr,power_conj ℓ j _ v hc,restricted_scale,he _ ι,reverse_powers,mul_comp,pow_comp,pow_comp,
    sub_comp,add_comp,X_comp,one_comp]

structure AllAdic (u : k →+* ℂ) (a b : ℕ) : Prop where
  finite : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : k →+* PadicAlgCl ℓ),
    (∃ τ : PadicAlgCl ℓ ≃+* ℂ, τ.toRingHom.comp ι = u) ∧
    ∀ (τ : PadicAlgCl ℓ →+* ℂ), τ.comp ι = u →
      ∀ j, LocalMatch (adic F P j ℓ ι) τ ℓ (factors F P u a b j)
  wild : ∀ (p : Nat.Primes) (j ℓ : ℕ) [Fact ℓ.Prime], p.val ≠ ℓ →
    ∀ (ι : k →+* PadicAlgCl ℓ) (Q : Ideal (𝓞 Qbar)) [Q.IsPrime]
      [Q.LiesOver (Ideal.span {(p.val : ℤ)})],
      swanAt F (adic F P j ℓ ι) Q = P.swanTerm (Q.under (𝓞 F)) ∧
      exponentAt F (adic F P j ℓ ι) Q = valuation F P p
  real : ∀ (v : Qbar →ₐ[ℚ] ℂ) (c : Absolute), (∀ x, v (c x) = conj (v x)) →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : k →+* PadicAlgCl ℓ) (j : ℕ),
      (adic F P j ℓ ι c).charpoly.reverse =
        (1 - C ((-1)^j) * X)^a * (1 + C ((-1)^j) * X)^b

theorem all_adic (u : k →+* ℂ) {a b : ℕ} (h : Parities F P a b) :
    AllAdic F P u a b := by
  refine ⟨?_,fun p j ℓ _ => valuation_twist F P p j ℓ,parities_twist F P h⟩
  intro ℓ _ ι
  obtain ⟨τ,hτ⟩ := exists_padicAlgCl_equiv ℓ u ι
  refine ⟨⟨τ,RingHom.ext hτ⟩,?_⟩
  intro v hv j p hne Q hQ hp
  have : Fact p.val.Prime := ⟨p.property⟩
  refine ⟨frob_exists Q p.val,?_⟩
  intro g hg
  obtain ⟨ht,he⟩ := at_absolute F P j p ℓ hne ι Q g hg
  refine ⟨ht,?_⟩
  rw [he,Polynomial.map_map,hv]
  rfl

end
end Level23.LineB.Rank127
