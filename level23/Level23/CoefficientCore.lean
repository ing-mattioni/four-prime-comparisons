module

@[expose] public section

/-!
# Arithmetic of the weight-one recurrence

These proofs use only Lean's standard library. The predicate `P` specifies the
indices at which the Hecke relation holds. The multiplicativity argument only
needs that each integer greater than one has a divisor greater than one in `P`.
The application in `Multiplicativity` takes `P` to be primality.
-/

namespace Level23

/-- Coefficient at exponent `k` for `r` distinct roots. The two-root
case represents the ramified prime. -/
def localTerm (r k : Nat) : Int :=
  if r = 3 then (k : Int) + 1
  else if r = 2 then 1
  else if r = 1 then (if k % 2 = 0 then 1 else 0)
  else if k % 3 = 0 then 1 else if k % 3 = 1 then -1 else 0

def HeckeLaw (P : Nat → Prop) (f χ : Nat → Int) : Prop :=
  ∀ p : Nat, P p → ∀ n : Nat,
    f (p * n) + (if p ∣ n then χ p * f (n / p) else 0) = f p * f n

namespace HeckeLaw

variable {P : Nat → Prop} {f χ : Nat → Int}

theorem prime_power (H : HeckeLaw P f χ) {p : Nat} (hp : P p) (hpos : 0 < p) (k : Nat) :
    f (p ^ (k + 2)) = f p * f (p ^ (k + 1)) - χ p * f (p ^ k) := by
  have h := H p hp (p * p ^ k)
  simp only [Nat.dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hpos] at h
  rw [Nat.pow_succ', Nat.pow_succ']
  omega

private theorem remove_factor (H : HeckeLaw P f χ) {p : Nat} (hp : P p) (n : Nat) :
    f (p * n) = f p * f n - (if p ∣ n then χ p * f (n / p) else 0) := by
  have := H p hp n
  omega

/-- For `m = p * t` coprime to `n`, the correction at `t * n`
is present exactly when the one at `t` is. Both lower indices on
the left are strictly smaller than `m`. -/
theorem multiplicative (H : HeckeLaw P f χ) (h1 : f 1 = 1)
    (divisor : ∀ m : Nat, 1 < m → ∃ p, P p ∧ 1 < p ∧ p ∣ m)
    {m n : Nat} (hmn : m.Coprime n) : f (m * n) = f m * f n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : 1 < m
    · obtain ⟨p,hp,hp1,hd⟩ := divisor m hm
      obtain ⟨t,rfl⟩ := hd
      have ht : t < p * t := by
        have h := Nat.div_lt_self (show 0 < p * t by omega) hp1
        rwa [Nat.mul_div_cancel_left _ (by omega)] at h
      obtain ⟨hpn,htn⟩ := Nat.coprime_mul_iff_left.mp hmn
      rw [Nat.mul_assoc, H.remove_factor hp (t * n), H.remove_factor hp t, ih t ht htn]
      by_cases hpt : p ∣ t
      · have ht' := Nat.lt_of_le_of_lt (Nat.div_le_self t p) ht
        have htn' := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hpt) htn
        have hd := Nat.dvd_trans hpt (Nat.dvd_mul_right t n)
        simp only [hd, hpt, ↓reduceIte]
        rw [Nat.mul_div_right_comm hpt, ih _ ht' htn',
          Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
      · have hd : ¬ p ∣ t * n := fun h ↦ hpt (hpn.dvd_of_dvd_mul_right h)
        simp only [hd, hpt, ↓reduceIte, Int.sub_zero, Int.mul_assoc]
    · have h : m = 0 ∨ m = 1 := by omega
      rcases h with rfl | rfl
      · rw [(Nat.coprime_zero_left _).mp hmn, Nat.zero_mul, h1, Int.mul_one]
      · rw [Nat.one_mul, h1, Int.one_mul]

/-- The four possible pairs of trace and determinant at the cubic's
primes, indexed by the number of distinct roots. -/
def cubicData (r : Nat) (a d : Int) : Prop :=
  (r = 3 ∧ a = 2 ∧ d = 1) ∨ (r = 2 ∧ a = 1 ∧ d = 0) ∨
  (r = 1 ∧ a = 0 ∧ d = -1) ∨ (r = 0 ∧ a = -1 ∧ d = 1)

private theorem local_step {r : Nat} {a d : Int} (h : cubicData r a d) (k : Nat) :
    localTerm r (k+2) = a * localTerm r (k+1) - d * localTerm r k := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simp [localTerm]
    omega
  · simp [localTerm]
  · simp [localTerm]
    repeat' first | omega | split
  · simp [localTerm]
    repeat' first | omega | split

theorem prime_power_explicit (H : HeckeLaw P f χ) (h1 : f 1 = 1)
    {p : Nat} (hp : P p) (hpos : 0 < p) {r : Nat} (hr : cubicData r (f p) (χ p))
    (k : Nat) : f (p ^ k) = localTerm r k := by
  suffices f (p ^ k) = localTerm r k ∧ f (p ^ (k+1)) = localTerm r (k+1) from this.1
  induction k with
  | zero =>
    have h : ∀ {s : Nat} {a d : Int}, cubicData s a d → a = localTerm s 1 := by
      intro s a d hs
      rcases hs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
    rw [Nat.pow_zero, Nat.pow_one, h1, h hr]
    simp [localTerm]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [H.prime_power hp hpos k, ih.1, ih.2, local_step hr k]

end HeckeLaw
end Level23
