module
public import Level23.Primitive

/-!
Generic cubic Jacobi laws used for the level-23 comparison.
These are hypotheses of the reduction. No instance is asserted here.
-/
@[expose] public section
namespace Level23.Eisenstein
open Normalize

def phase (n : ℤ) : ZMod 3 := ↑((n^2-1)/3 : ℤ)

/-- The exponent of the cubic Jacobi symbol (a+bω / n)₃.
One may assign exponent zero to nonunits. The 'period' field is the
consequence of cubic reciprocity for primary numerators obtained by
moving the rational denominator to the numerator position. -/
structure Laws where
  j : ℤ → ℤ → ℤ → ZMod 3
  rational : ∀ {n a b : ℤ}, IsCoprime 3 n → n ∣ b → j n a b = 0
  scale : ∀ {n r : ℤ} (a b : ℤ), IsCoprime 3 n → IsCoprime r n →
    j n (r*a) (r*b) = j n a b
  times_s : ∀ {n : ℤ} (a b : ℤ), IsCoprime 3 n →
    j n (a-2*b) (2*a-b) = j n a b
  times_omega : ∀ {n a b : ℤ}, IsCoprime 3 n → IsCoprime (norm a b) n →
    j n (-b) (a-b) = j n a b + phase n
  product : ∀ {n m a b : ℤ}, IsCoprime 3 n → IsCoprime 3 m →
    IsCoprime (norm a b) n → IsCoprime (norm a b) m →
    j (n*m) a b = j n a b + j m a b
  period : ∀ {n m a b : ℤ}, (3:ℤ) ∣ b → ¬ (3:ℤ) ∣ a →
    IsCoprime 3 n → IsCoprime 3 m → IsCoprime (norm a b) n →
    IsCoprime (norm a b) m → norm a b ∣ n-m → j n a b = j m a b
  two : ∀ {a b : ℤ}, IsCoprime (norm a b) 2 → (j 2 a b = 0 ↔ (2:ℤ) ∣ b)
  local_test : ∀ {p : ℕ} [Fact p.Prime], 3 < p → ∀ x y : ℤ,
    IsCoprime (x^2 + 3*y^2) (p:ℤ) →
    (∃ z : ZMod p, (x:ZMod p)^2 + 3*(y:ZMod p)^2 = z^3) →
    (PairCube (x:ZMod p) (y:ZMod p) ↔ j p (x+y) (2*y) = 0)

namespace Laws
variable (L : Laws) {n m a b c d u l t : ℤ}

theorem strip (hn : IsCoprime 3 n) (hs : Strip l t a b) :
    L.j n l (-3*t) = L.j n a b := by
  rcases hs with ⟨rfl,h⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [h]
  · exact L.scale a _ hn hn.neg_left
  · exact (L.scale _ _ hn hn.neg_left).trans (L.times_s a b hn)

theorem rotate (hn : IsCoprime 3 n) (hc : IsCoprime (norm c d) n)
    (hr : Rotate a b c d u) : L.j n a b = L.j n c d + u * phase n := by
  rcases hr with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · simp
  · simpa using L.times_omega hn hc
  · have hh : IsCoprime (norm (-d) (c-d)) n := by
      rwa [show norm (-d) (c-d) = norm c d by unfold norm; ring]
    have h := L.times_omega hn hh
    rw [L.times_omega hn hc, neg_sub, show -d-(c-d) = -c by ring] at h
    rw [h]; push_cast; ring

theorem cube_mul (hn : IsCoprime 3 n) (hm : IsCoprime 3 m)
    (hc : IsCoprime (norm a b) n) (hd : IsCoprime (norm a b) m) :
    L.j (n^3*m) a b = L.j m a b := by
  rw [L.product hn.pow_right hm hc.pow_right hd, pow_succ,
      L.product hn.pow_right hn hc.pow_right hc, pow_two, L.product hn hn hc hc]
  generalize L.j n a b = v
  generalize L.j m a b = w
  exact (by decide : ∀ v w : ZMod 3, v+v+v+w=w) v w

end Laws
end Level23.Eisenstein

/-! The two reciprocity steps and the cancellation of the unit correction. -/
namespace Level23.Eisenstein
open Normalize

variable {p : ℕ} [hp : Fact p.Prime] {k m X Y f l t a b c d u : ℤ}

/-- After normalization a unit Y forces X to vanish modulo 3.
In particular the depth-zero branch of strip_exists is superfluous here. -/
theorem three_dvd_X (hp3 : 3 < p) (hg : Good p k m X Y) : (3:ℤ) ∣ X := by
  have hn : (p:ZMod 3) ≠ 0 := by
    intro hz
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp.out).mp
      ((ZMod.natCast_eq_zero_iff p 3).mp hz)
    omega
  have hy : (Y:ZMod 3) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd Y 3).mp hg.2.2.2
  have hk : (k:ZMod 3) ≠ 0 := by
    rcases hg.2.1 with h|⟨h,_⟩ <;> rw [h] <;> decide
  have hm : (m:ZMod 3) ≠ 0 := by
    rcases hg.2.2.1 with h|⟨h,_⟩ <;> rw [h] <;> decide
  have he := congrArg (fun w : ℤ ↦ (w : ZMod 3)) hg.1
  push_cast at he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd X 3).mp
  by_contra hx
  have hz : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x^2+23*y^2 = 0 := by decide
  exact mul_ne_zero (mul_ne_zero hk (pow_ne_zero 3 hm)) hn (he.symm.trans (hz _ _ hx hy))

private theorem cp3 (hp3 : 3 < p) : IsCoprime 3 (p:ℤ) := by
  apply prime_coprime (q:=3) (by decide)
  intro hd
  have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp.out).mp
    (by exact_mod_cast hd)
  omega

private theorem phase_aux {n : ℤ} (hn : ¬ (3:ℤ) ∣ n) : (3:ℤ) ∣ n^2-1 := by
  have hn' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hn
  change ((3:ℕ):ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact (by decide : ∀ z : ZMod 3, z ≠ 0 → z^2-1 = 0) _ hn'

theorem Data.cancel_phase (h : Data k X Y f l t a b c d u) (hg : Good p k m X Y) :
    (u:ZMod 3)*phase p = 2*((u:ZMod 3)*phase (2*Y)) := by
  rcases h.correction with rfl|hx
  · simp
  have hh := unit_correction hg hx
  have ht := phase_aux (n:=2*Y) (by have := hg.2.2.2; omega)
  rw [show (2*Y)^2 = 4*Y^2 by ring] at ht
  have he : phase p = 2*phase (2*Y) := by
    unfold phase
    rw [show (2*Y)^2 = 4*Y^2 by ring]
    have hd : ((3:ℕ):ℤ) ∣ ((p:ℤ)^2-1)/3 - 2*((4*Y^2-1)/3) := by
      norm_num
      omega
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
    push_cast at hz
    exact sub_eq_zero.mp hz
  rw [he]; ring

theorem Data.transport (L : Laws) (h : Data k X Y f l t a b c d u)
    (hp3 : 3 < p) (h101 : p ≠ 101) (hg : Good p k m X Y) :
    L.j p a b = 2*L.j 2 a b := by
  have h3 := cp3 hp3
  have hy : IsCoprime (3:ℤ) Y := prime_coprime (q:=3) (by decide) hg.2.2.2
  have ht : IsCoprime (3:ℤ) 2 := by decide
  have hv := ht.mul_right hy
  have hw : IsCoprime (3:ℤ) (-(f*m)) := by
    rw [h.scale]
    rcases hg.2.2.1 with h1|⟨h1,_⟩ <;> rw [h1] <;> split <;> decide
  obtain ⟨hc,hp'⟩ := h.coprime_denoms hp3 h101 hg
  have h2y := h.at_two_y hp3 h101 hg
  have hj := L.period h.primary h.unit (hv.pow_right (n:=2))
    ((hw.pow_right (n:=3)).mul_right h3) h2y.pow_right
    (hc.pow_right.mul_right hp') (h.congruence hg)
  rw [L.cube_mul hw h3 hc hp', pow_two, L.product hv hv h2y h2y] at hj
  have hδ : IsCoprime (norm a b) (2*Y) := h.rotate.norm_eq.symm ▸ h2y
  have hz : L.j Y a b = 0 := by
    rw [← L.strip hy h.strip]
    apply L.rational hy
    have hf := h.scale
    have hs := h.second
    split at hf <;> subst f
    · exact ⟨-6,by linear_combination -3*hs⟩
    · exact ⟨-3,by have : t = Y := by omega
                   rw [this]; ring⟩
  have he := L.rotate hv h2y h.rotate
  rw [L.product ht hy hδ.of_mul_right_left hδ.of_mul_right_right, hz, add_zero] at he
  rw [L.rotate h3 hp' h.rotate, ← hj, he, h.cancel_phase hg]
  ring

end Level23.Eisenstein

/-! Conditional derivation of the comparison from general cubic Jacobi laws. -/
namespace Level23.Eisenstein
open Normalize

variable {p : ℕ} [hp : Fact p.Prime] {k m X Y f l t a b c d u : ℤ}

theorem Data.test (L : Laws) (h : Data k X Y f l t a b c d u)
    (hp3 : 3 < p) (h101 : p ≠ 101) (hg : Good p k m X Y) :
    Test p X Y ↔ L.j p a b = 0 := by
  have hn {q : ℕ} (hq : q.Prime) (hne : p ≠ q) : IsCoprime (q:ℤ) (p:ℤ) :=
    prime_coprime hq fun hd ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp
      (by exact_mod_cast hd)).symm
  have ht : IsCoprime (2:ℤ) (p:ℤ) := hn (q:=2) (by decide) (by omega)
  have h3 : IsCoprime (3:ℤ) (p:ℤ) := hn (q:=3) (by decide) (by omega)
  have hf : IsCoprime f (p:ℤ) := by rw [h.scale]; split; exact isCoprime_one_left; exact ht
  have hv := ht.mul_left (coprime_p hp3 h101 hg).symm
  have hs : IsCoprime (-4*Y^2) (p:ℤ) := by
    rw [show -4*Y^2 = -((2*Y)^2) by ring]
    exact (hv.pow_left).neg_left
  have he : (-4*X*Y^2)^2 + 3*(12*Y^3)^2 = (4*Y^2)^3 + (p:ℤ)*(16*Y^4*k*m^3) := by
    linear_combination 16*Y^4*hg.1
  have hc : IsCoprime ((-4*X*Y^2)^2 + 3*(12*Y^3)^2) (p:ℤ) := by
    rw [he,show 4*Y^2 = (2*Y)^2 by ring]
    exact (hv.pow_left.pow_left).add_mul_left_left _
  have hz : ∃ z : ZMod p, ((-4*X*Y^2:ℤ):ZMod p)^2 + 3*((12*Y^3:ℤ):ZMod p)^2 = z^3 := by
    refine ⟨↑(4*Y^2:ℤ),?_⟩
    simpa using congrArg (fun w : ℤ ↦ (w : ZMod p)) he
  have hj := L.local_test hp3 _ _ hc hz
  rw [show -4*X*Y^2+12*Y^3 = (-4*Y^2)*(f*l) by linear_combination 4*Y^2*h.first,
      show 2*(12*Y^3) = (-4*Y^2)*(f*(-3*t)) by linear_combination -12*Y^2*h.second,
      L.scale _ _ h3 hs, L.scale _ _ h3 hf, L.strip h3 h.strip] at hj
  simpa [Test] using hj

theorem transfer_of_laws (L : Laws) : Transfer := by
  intro p hp hp3 _ h101 k m X Y hg
  obtain ⟨f,l,t,a,b,c,d,u,h⟩ := data_exists hp3 hg
  have hc := (h.at_two_y hp3 h101 hg).of_mul_right_left
  rw [← h.rotate.norm_eq] at hc
  rw [h.test L hp3 h101 hg,h.transport L hp3 h101 hg,
    mul_eq_zero, or_iff_right (by decide : (2:ZMod 3) ≠ 0), L.two hc, h.strip.two]
  unfold ResidueTwo
  rw [← h.scale, cubeAtTwo_iff]
  have hs := h.second
  have hf := h.scale
  split at hf <;> subst f <;> omega

theorem comparison_of_laws (L : Laws) :
    ∀ (p : ℕ) [Fact p.Prime], e p = (rootCount p : ℤ)-1 :=
  via_transfer (transfer_of_laws L)

end Level23.Eisenstein
