module
public import Level23.PrimeReduction
@[expose] public section
namespace Level23.Eisenstein
variable {a b u v n m : ℤ}

private theorem quotient_mul {K : Type*} [Field K] {w : K} (hw : IsPrimitiveRoot w 3)
    (a b u v : ℤ) :
    Local.quotient w (a*u-b*v) (a*v+b*u-b*v) =
      Local.quotient w a b * Local.quotient w u v := by
  unfold Local.quotient
  push_cast
  rw [div_mul_div_comm]
  congr 1
  · linear_combination -(b:K)*v*Local.root_eq hw
  · linear_combination -(b:K)*v*Local.root_eq hw - (b:K)*v*w*hw.pow_eq_one

theorem symbol_mul {p : ℕ} [hp : Fact p.Prime] (h3 : p ≠ 3)
    (hc : IsCoprime (norm a b) (p:ℤ)) (hd : IsCoprime (norm u v) (p:ℤ)) :
    Local.symbol p (a*u-b*v) (a*v+b*u-b*v) = Local.symbol p a b + Local.symbol p u v := by
  have he : IsCoprime (norm (a*u-b*v) (a*v+b*u-b*v)) (p:ℤ) := by
    rw [norm_mul]; exact hc.mul_left hd
  have hw := Local.primitive h3
  rw [← Local.power_inj (Local.basis_primitive p hw),Local.power_add (Local.basis_primitive p hw),
    Local.spec h3 he,Local.spec h3 hc,Local.spec h3 hd,quotient_mul hw,mul_pow]

theorem jacobi_mul (hn : IsCoprime 3 n) (hc : IsCoprime (norm a b) n)
    (hd : IsCoprime (norm u v) n) :
    jacobi n (a*u-b*v) (a*v+b*u-b*v) = jacobi n a b + jacobi n u v := by
  unfold jacobi
  have hh : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p ∧ (p:ℤ) ∣ n) →
      (l.map (fun p ↦ Local.symbol p (a*u-b*v) (a*v+b*u-b*v))).sum =
      (l.map (fun p ↦ Local.symbol p a b)).sum + (l.map (fun p ↦ Local.symbol p u v)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨hp,hp'⟩ := hl p List.mem_cons_self
      have : Fact p.Prime := ⟨hp⟩
      simp only [List.map_cons,List.sum_cons]
      rw [ih (fun q h ↦ hl q (List.mem_cons_of_mem _ h)),symbol_mul (factor_ne_three hn hp')
        (hc.of_isCoprime_of_dvd_right hp') (hd.of_isCoprime_of_dvd_right hp')]
      ring
  exact hh _ (fun _ h ↦ ⟨Nat.prime_of_mem_primeFactorsList h,
    Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactorsList h)⟩)

/-- The only remaining cases are primary numerators of prime norm. -/
def PrimePeriodicity : Prop :=
  ∀ {a b : ℤ}, (3:ℤ) ∣ b → ¬ (3:ℤ) ∣ a → (norm a b).toNat.Prime →
    ∀ {n m : ℤ}, IsCoprime 3 n → IsCoprime 3 m → IsCoprime (norm a b) n →
      IsCoprime (norm a b) m → norm a b ∣ n-m → jacobi n a b = jacobi m a b

theorem norm_pos (ha : ¬ (3:ℤ) ∣ a) (b : ℤ) : 0 < norm a b := by
  have h : a ≠ 0 := by intro h; exact ha (by rw [h]; simp)
  unfold norm
  nlinarith [sq_pos_of_ne_zero h,sq_nonneg (a-b),sq_nonneg b]

theorem primary_prime_to_three (ha : ¬ (3:ℤ) ∣ a) (hb : (3:ℤ) ∣ b) :
    ¬ (3:ℤ) ∣ norm a b := by
  intro hd
  have he : (3:ℤ) ∣ a^2 := by
    rw [show a^2=norm a b + (a-b)*b by unfold norm; ring]
    exact dvd_add hd (dvd_mul_of_dvd_right hb _)
  exact ha ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_of_dvd_pow he)


theorem extract (ha : ¬ (3:ℤ) ∣ a) (hb : (3:ℤ) ∣ b) (h : 1 < norm a b) :
    ∃ u v c d : ℤ, 1 < norm u v ∧ (v = 0 ∨ (norm u v).toNat.Prime) ∧
      (3:ℤ) ∣ v ∧ (3:ℤ) ∣ d ∧ a = u*c-v*d ∧ b = u*d+v*c-v*d := by
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show (norm a b).toNat ≠ 1 by omega)
  have : Fact q.Prime := ⟨hq⟩
  have hd : (q:ℤ) ∣ norm a b := by
    have hh := Int.natCast_dvd_natCast.mpr hq'
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ norm a b)] at hh
  have h3 : q ≠ 3 := by rintro rfl; exact primary_prime_to_three ha hb hd
  have ht : 1 < (q:ℤ) := by exact_mod_cast hq.one_lt
  by_cases hh : (q:ℤ) ∣ b
  · have hx : (q:ℤ) ∣ a := by
      apply (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow (n:=2)
      rw [show a^2=norm a b + (a-b)*b by unfold norm; ring]
      exact dvd_add hd (dvd_mul_of_dvd_right hh _)
    obtain ⟨c,rfl⟩ := hx
    obtain ⟨d,rfl⟩ := hh
    have hdd : (3:ℤ) ∣ d := by
      rcases (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_or_dvd hb with he|he
      · exact (h3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp
          (by exact_mod_cast he)).symm).elim
      · exact he
    exact ⟨q,0,c,d,by unfold norm; nlinarith,Or.inl rfl,dvd_zero _,hdd,by ring,by ring⟩
  · obtain ⟨u,v,c,d,he,hv,hd',hu,hb'⟩ := primary_factor hd hb hh h3
    exact ⟨u,v,c,d,he.symm ▸ ht,Or.inr (by rw [he,Int.toNat_natCast]; exact hq),hv,hd',hu,hb'⟩

theorem periodic_aux (law : PrimePeriodicity) (a b : ℤ) (hb : (3:ℤ) ∣ b) (ha : ¬ (3:ℤ) ∣ a)
    (hn : IsCoprime 3 n) (hm : IsCoprime 3 m) (hcn : IsCoprime (norm a b) n)
    (hcm : IsCoprime (norm a b) m) (he : norm a b ∣ n-m) :
    jacobi n a b = jacobi m a b := by
  by_cases h : 1 < norm a b
  · obtain ⟨u,v,c,d,hu,hp,hv,hd,ha',hb'⟩ := extract ha hb h
    rw [ha',hb',norm_mul] at he hcn hcm
    rw [ha'] at ha
    rw [ha',hb']
    obtain ⟨h1,h2⟩ := IsCoprime.mul_left_iff.mp hcn
    obtain ⟨h3,h4⟩ := IsCoprime.mul_left_iff.mp hcm
    have hc : ¬ (3:ℤ) ∣ c := by
      intro hx
      exact ha (dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_left hv _))
    have hu' : ¬ (3:ℤ) ∣ u := by
      intro hx
      exact ha (dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hv _))
    have hi := periodic_aux law c d hd hc hn hm h2 h4 (dvd_of_mul_left_dvd he)
    rw [jacobi_mul hn h1 h2,jacobi_mul hm h3 h4,hi]
    congr 1
    rcases hp with rfl|hp
    · rw [jacobi_rational hn (dvd_zero _),jacobi_rational hm (dvd_zero _)]
    · exact law hv hu' hp hn hm h1 h3 (dvd_of_mul_right_dvd he)
  · have h0 : b = 0 := by
      obtain ⟨k,hk⟩ := hb
      unfold norm at h
      by_contra hn0
      have hh : k ≠ 0 := by omega
      nlinarith [sq_nonneg (2*a-b),sq_pos_of_ne_zero hh,congrArg (fun x : ℤ ↦ x^2) hk]
    rw [h0,jacobi_rational hn (dvd_zero _),jacobi_rational hm (dvd_zero _)]
termination_by (norm a b).toNat
decreasing_by
  rw [ha',hb',norm_mul]
  have hx := norm_pos hc d
  have ht : norm c d < norm u v * norm c d := by nlinarith
  omega

theorem periodicity_of_prime (law : PrimePeriodicity) : Periodicity := by
  intro n m a b hb ha
  exact periodic_aux law a b hb ha

theorem comparison_of_prime_periodicity (law : PrimePeriodicity) :
    ∀ (p : ℕ) [Fact p.Prime], e p = (rootCount p : ℤ)-1 :=
  comparison_of_periodicity (periodicity_of_prime law)

end Level23.Eisenstein
