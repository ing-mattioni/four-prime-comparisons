module
public import Level23.PrimeLaws

/-!
The cubic Jacobi exponent with a rational denominator. Only periodicity
in that denominator for primary numerators is left as a hypothesis.
-/
@[expose] public section
noncomputable section
namespace Level23.Eisenstein

def jacobi (n a b : ℤ) : ZMod 3 :=
  (n.natAbs.primeFactorsList.map (fun p ↦ Local.symbol p a b)).sum

variable {n m a b r : ℤ}

theorem jacobi_prime {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    jacobi p a b = Local.symbol p a b := by
  simp [jacobi,Nat.primeFactorsList_prime hp]

theorem nz3 (hn : IsCoprime 3 n) : n ≠ 0 := by
  rintro rfl
  have hh := isCoprime_zero_right.mp hn
  norm_num [Int.isUnit_iff] at hh

theorem jacobi_product (hn : IsCoprime 3 n) (hm : IsCoprime 3 m) (a b : ℤ) :
    jacobi (n*m) a b = jacobi n a b + jacobi m a b := by
  unfold jacobi
  rw [Int.natAbs_mul]
  have h := Nat.perm_primeFactorsList_mul (Int.natAbs_ne_zero.mpr (nz3 hn))
    (Int.natAbs_ne_zero.mpr (nz3 hm))
  rw [(h.map (fun p ↦ Local.symbol p a b)).sum_eq, List.map_append,List.sum_append]

theorem factor_ne_three {p : ℕ} (hn : IsCoprime 3 n) (hd : (p:ℤ) ∣ n) : p ≠ 3 := by
  rintro rfl
  have hh := hn.isUnit_of_dvd hd
  norm_num [Int.isUnit_iff] at hh

theorem jacobi_rational (hn : IsCoprime 3 n) (hd : n ∣ b) : jacobi n a b = 0 := by
  unfold jacobi
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactorsList hp⟩
  have hd' := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactorsList hp)
  exact Local.symbol_rational (factor_ne_three hn hd') (hd'.trans hd)

theorem jacobi_scale (hn : IsCoprime 3 n) (hr : IsCoprime r n) (a b : ℤ) :
    jacobi n (r*a) (r*b) = jacobi n a b := by
  unfold jacobi
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactorsList hp⟩
  have hd := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactorsList hp)
  exact Local.symbol_scale (factor_ne_three hn hd) (hr.of_isCoprime_of_dvd_right hd) a b

theorem jacobi_s (hn : IsCoprime 3 n) (a b : ℤ) :
    jacobi n (a-2*b) (2*a-b) = jacobi n a b := by
  unfold jacobi
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactorsList hp⟩
  have hd := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactorsList hp)
  exact Local.symbol_s (factor_ne_three hn hd) a b

private theorem phase_div (hn : IsCoprime 3 n) : n^2 = 3*((n^2-1)/3)+1 := by
  have hh : ¬ (3:ℤ) ∣ n := by
    intro hd
    have := hn.isUnit_of_dvd hd
    norm_num [Int.isUnit_iff] at this
  have h := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hh
  have he : ((3:ℕ):ℤ) ∣ n^2-1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact (by decide : ∀ x : ZMod 3, x ≠ 0 → x^2-1=0) _ h
  omega

theorem phase_product (hn : IsCoprime 3 n) (hm : IsCoprime 3 m) :
    phase (n*m) = phase n + phase m := by
  let x := (n^2-1)/3
  let y := (m^2-1)/3
  have he : ((n*m)^2-1)/3 = x+y+3*x*y := by
    rw [mul_pow,phase_div hn,phase_div hm]
    change ((3*x+1)*(3*y+1)-1)/3 = _
    rw [show (3*x+1)*(3*y+1)-1=3*(x+y+3*x*y) by ring]
    omega
  unfold phase
  rw [he]
  push_cast
  rw [show (3:ZMod 3)=0 by decide,zero_mul,zero_mul,add_zero]

private theorem omega_list (l : List ℕ) (hl : ∀ q ∈ l, Nat.Prime q)
    (hn : IsCoprime 3 (l.prod:ℤ)) (hc : IsCoprime (norm a b) (l.prod:ℤ)) :
    jacobi l.prod (-b) (a-b) = jacobi l.prod a b + phase l.prod := by
  induction l with
  | nil => simp [phase,jacobi]
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have : Fact p.Prime := ⟨hp⟩
    rw [List.prod_cons,Nat.cast_mul] at hn hc ⊢
    obtain ⟨h1,h2⟩ := IsCoprime.mul_right_iff.mp hn
    obtain ⟨h3,h4⟩ := IsCoprime.mul_right_iff.mp hc
    have hx : p ≠ 3 := factor_ne_three h1 (dvd_refl _)
    rw [jacobi_product h1 h2,jacobi_product h1 h2,phase_product h1 h2,
      jacobi_prime hp,jacobi_prime hp,Local.symbol_omega hx h3,
      ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) h2 h4]
    ring

theorem jacobi_omega (hn : IsCoprime 3 n) (hc : IsCoprime (norm a b) n) :
    jacobi n (-b) (a-b) = jacobi n a b + phase n := by
  have hh : ∀ x : ℤ, IsCoprime x n → IsCoprime x (n.natAbs.primeFactorsList.prod:ℤ) := by
    intro x h
    rw [Nat.prod_primeFactorsList (Int.natAbs_ne_zero.mpr (nz3 hn)),Int.natCast_natAbs]
    exact h.abs_right
  have he := omega_list _ (fun _ h ↦ Nat.prime_of_mem_primeFactorsList h) (hh _ hn) (hh _ hc)
  rw [Nat.prod_primeFactorsList (Int.natAbs_ne_zero.mpr (nz3 hn))] at he
  have heq : phase (n.natAbs:ℤ) = phase n := by simp [phase,Int.natCast_natAbs]
  rw [heq] at he
  simpa only [jacobi,Int.natAbs_natCast] using he

/-- Rational-denominator periodicity. Classical cubic reciprocity gives
this by interchanging numerator and denominator twice. -/
def Periodicity : Prop :=
  ∀ {n m a b : ℤ}, (3:ℤ) ∣ b → ¬ (3:ℤ) ∣ a →
    IsCoprime 3 n → IsCoprime 3 m → IsCoprime (norm a b) n →
    IsCoprime (norm a b) m → norm a b ∣ n-m → jacobi n a b = jacobi m a b

def lawsOfPeriodicity (h : Periodicity) : Laws where
  j := jacobi
  rational := jacobi_rational
  scale := fun a b hn hr ↦ jacobi_scale hn hr a b
  times_s := fun a b hn ↦ jacobi_s hn a b
  times_omega := jacobi_omega
  product := fun hn hm _ _ ↦ jacobi_product hn hm _ _
  period := h
  two := by
    intro a b hc
    simpa [jacobi,Nat.primeFactorsList_prime (by decide : Nat.Prime 2)] using Local.symbol_two hc
  local_test := by
    intro p hp hp3 x y hc hz
    rw [jacobi_prime hp.out]
    exact Local.local_test hp3 x y hc hz

theorem comparison_of_periodicity (h : Periodicity) :
    ∀ (p : ℕ) [Fact p.Prime], e p = (rootCount p : ℤ)-1 :=
  comparison_of_laws (lawsOfPeriodicity h)

end Level23.Eisenstein
