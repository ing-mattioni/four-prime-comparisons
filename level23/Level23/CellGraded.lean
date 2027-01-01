module
public import Level23.CellAdic
public import Level23.GeoBridgeRegular

/-! A finite product of distinct Tate twists. An arithmetic Frobenius
power acts by pairwise distinct scalars on its coordinates. -/
@[expose] public section
open NumberField Representation
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin LineB.Tate LineB.Corner

local notation "Qbar" => AlgebraicClosure ℚ
variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    (ρ : Representation k Absolute V) (ℓ r : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)

def graded : Representation k Absolute (Fin (r+1) → V) where
  toFun g := LinearMap.pi fun j =>
    (cyclotomic ρ ℓ j.val i g).comp (LinearMap.proj j)
  map_one' := by
    apply LinearMap.ext
    intro x
    funext j
    change cyclotomic ρ ℓ j.val i 1 (x j) = x j
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext j
    change cyclotomic ρ ℓ j.val i (g*h) (x j) =
      cyclotomic ρ ℓ j.val i g (cyclotomic ρ ℓ j.val i h (x j))
    rw [map_mul]; rfl

omit [CharZero k] in
theorem graded_apply (g : Absolute) (x : Fin (r+1) → V) (j : Fin (r+1)) :
    graded ρ ℓ r i g x j = cyclotomic ρ ℓ j.val i g (x j) := rfl

omit [CharZero k] in
theorem finite_exponent (hρ : (Set.range ρ).Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ g : Absolute, ρ (g^n) = 1 := by
  have := finite_group_image ρ hρ
  refine ⟨Nat.card (GroupImage ρ),Nat.card_pos,fun g => ?_⟩
  let f := ρ.toHomUnits.rangeRestrict
  have ht : f (g ^ Nat.card (GroupImage ρ)) = 1 := by
    rw [map_pow]; exact pow_card_eq_one'
  exact congrArg (fun u : GroupImage ρ => u.val.val) ht

omit [CharZero k] in
theorem scalar_frobenius (hρ : (Set.range ρ).Finite) :
    ∃ g : Absolute, ∃ a : ℕ, 1 < a ∧
      ∀ (j : ℕ) (x : V), cyclotomic ρ ℓ j i g x = (a : k)^j • x := by
  obtain ⟨p,hp',hp⟩ := Nat.exists_infinite_primes (ℓ+1)
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime
    (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨⟨Q,hQ,hpQ⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 Qbar)
  obtain ⟨g,hg⟩ := frob_exists Q p
  obtain ⟨n,hn,he⟩ := finite_exponent ρ hρ
  refine ⟨g^n,p^n,one_lt_pow₀ hp.one_lt hn.ne',fun j x => ?_⟩
  change power ℓ j i (g^n) • ρ (g^n) x = _
  rw [map_pow,power_frob ℓ j i Q (Nat.lt_of_succ_le hp').ne' hg,he,Module.End.one_apply,
    Nat.cast_pow,← pow_mul,← pow_mul,mul_comm j n]

variable {ρ ℓ r i}

def Supported (W : Subrepresentation (graded ρ ℓ r i)) (j : Fin (r+1)) : Prop :=
  ∀ x : W.toSubmodule, ∀ b, b ≠ j → x.val b = 0

def project (W : Subrepresentation (graded ρ ℓ r i)) (j : Fin (r+1)) :
    IntertwiningMap W.toRepresentation (cyclotomic ρ ℓ j.val i) where
  toLinearMap := (LinearMap.proj j).comp W.toSubmodule.subtype
  isIntertwining' _ := LinearMap.ext fun _ => rfl

end
end Level23.Cell
