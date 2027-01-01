module
public import Level23.Span128Laurent
public import Level23.CellArtTwist

/-! Joint density at a single coefficient prime for the Artin–Tate group.
A positive power of an arithmetic Frobenius lies in the kernel of the finite
quotient. Its cyclotomic powers are distinct, giving infinitely many values
over every component. No independence of fields or disjointness is assumed. -/

@[expose] public section
open NumberField Level23.Artin
open scoped Classical
namespace Level23.LineB.Density
noncomputable section
open Tate

local notation "Qbar" => AlgebraicClosure ℚ

variable {Γ k : Type*} [Group Γ] [Field k]
    (q : Absolute →* Γ) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)

def character : Absolute →* kˣ :=
  (Units.map i.toMonoidHom).comp (cyclo ℓ)

def joint : Absolute →* Γ × kˣ :=
  q.prod (character ℓ i)

theorem power_eq (j : ℕ) (g : Absolute) :
    power ℓ j i g = (character ℓ i g).val ^ j := by
  rw [power,MonoidHom.pow_apply]
  rfl

variable [Finite Γ]

theorem kernel_value :
    ∃ (g : Absolute) (a : ℕ), 1 < a ∧ q g = 1 ∧ (character ℓ i g).val = (a : k) := by
  obtain ⟨p,hp',hp⟩ := Nat.exists_infinite_primes (ℓ+1)
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime
    (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨⟨Q,hQ,hpQ⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 Qbar)
  obtain ⟨g,hg⟩ := frob_exists Q p
  refine ⟨g ^ Nat.card Γ, p ^ Nat.card Γ, one_lt_pow₀ hp.one_lt Nat.card_pos.ne',
    by rw [map_pow,pow_card_eq_one'],?_⟩
  have he : (character ℓ i g).val = (p : k) := by
    change i (cyclo ℓ g).val = _
    rw [cyclo_frob ℓ Q (Nat.lt_of_succ_le hp').ne' hg,map_natCast]
  rw [map_pow,Units.val_pow_eq_pow_val,he,Nat.cast_pow]

variable [CharZero k]

theorem cyclo_fibre (hq : Function.Surjective q) (b : Γ) :
    (fibre (joint q ℓ i) b).Infinite := by
  obtain ⟨g,a,ha,hg,he⟩ := kernel_value q ℓ i
  obtain ⟨x,hx⟩ := hq b
  let f (n : ℕ) : k := (character ℓ i x).val * ((a ^ n : ℕ) : k)
  have inj : Function.Injective f := by
    intro m n e
    exact (pow_right_strictMono₀ ha).injective
      (Nat.cast_injective (R := k) (mul_left_cancel₀ (character ℓ i x).ne_zero e))
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  refine ⟨x * g ^ n,?_,?_⟩
  · change q _ = b
    rw [map_mul,map_pow,hg,one_pow,mul_one,hx]
  · change (character ℓ i _).val = _
    rw [map_mul,map_pow,Units.val_mul,Units.val_pow_eq_pow_val,he]
    simp only [f,Nat.cast_pow]

theorem cyclo_dense (hq : Function.Surjective q) :
    Dense (joint q ℓ i) coordinates :=
  (dense_iff _).mpr (cyclo_fibre q ℓ i hq)

end
end Level23.LineB.Density
