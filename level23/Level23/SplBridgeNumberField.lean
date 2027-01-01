module
public import Level23.SplBridgeChange
public import Level23.SplBridgeConjugate
public import Level23.SplBridgeRamification
public import Level23.Inertia

/-! All primes, all lifts of arithmetic Frobenius, and all coefficient
embeddings. Equality is stated for the action on the actual subspace of
inertia invariants, also at ramified primes. -/
@[expose] public section
open NumberField Module
open scoped Classical Pointwise
namespace Level23.LineB.Corner.Piece
noncomputable section

variable {X k K : Type*} [Field k] [CharZero k] [Field K] [CharZero K]
  [Fintype X] [DecidableEq X]

section
variable {G : Type*} [Group G] {σ : G →* Equiv.Perm X}
  (P : Piece σ k) (I : Subgroup G) (a g : G)

theorem euler_conj (hg : g ∈ Subgroup.normalizer I)
    (h : MulAut.conj a g ∈ Subgroup.normalizer (I.map (MulAut.conj a : G →* G))) :
    P.euler (I.map (MulAut.conj a)) (MulAut.conj a g) = P.euler I g := by
  rw [P.euler_eq _ _ (P.stable _ h),P.euler_eq _ g (P.stable _ hg)]
  exact Local.factor_conj P.rep I a g _ _

end

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {σ : Gal(L/ℚ) →* Equiv.Perm X} (P : Piece σ k)

theorem euler_independent (p : Ideal ℤ) (Q W : Ideal (𝓞 L))
    [Q.IsMaximal] [W.IsMaximal] [Q.LiesOver p] [W.LiesOver p]
    (g h : Gal(L/ℚ)) (hg : IsArithFrobAt ℤ g Q) (hh : IsArithFrobAt ℤ h W) :
    P.euler (Q.inertia _) g = P.euler (W.inertia _) h := by
  obtain ⟨a,ha⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p Q W Gal(L/ℚ)
  have he := hg.conj a
  rw [ha] at he
  have hn := Local.frobenius_normalizes W he
  have hi : W.inertia Gal(L/ℚ) = (Q.inertia Gal(L/ℚ)).map (MulAut.conj a : Gal(L/ℚ) →* Gal(L/ℚ)) := by
    rw [← ha,Ideal.inertia_smul]
  refine Eq.trans ?_ (P.lift_independent _ hn
    (Local.frobenius_normalizes W hh) (Local.frobenius_coset W he hh))
  rw [hi] at hn ⊢
  exact (P.euler_conj _ a g (Local.frobenius_normalizes Q hg) hn).symm

def AtPrime (p : Nat.Primes) (D : Polynomial k) : Prop :=
  ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p.val : ℤ)})],
  ∀ g : Gal(L/ℚ), IsArithFrobAt ℤ g Q → P.euler (Q.inertia _) g = D

theorem exists_unique_factor (p : Nat.Primes) : ∃! D, P.AtPrime p D := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨Q,hQ,hp,g,hg⟩ := exists_prime_frob (K := L) p.val
  refine ⟨P.euler (Q.inertia _) g,?_,fun D hD => (hD Q g hg).symm⟩
  intro W _ _ h hh
  exact P.euler_independent (Ideal.span {(p.val : ℤ)}) W Q h g hh hg

def localEuler (p : Nat.Primes) : Polynomial k :=
  (P.exists_unique_factor p).choose

theorem local_spec (p : Nat.Primes) : P.AtPrime p (P.localEuler p) :=
  (P.exists_unique_factor p).choose_spec.1

theorem local_extend (ι : k →+* K) (p : Nat.Primes) :
    (P.extend ι).localEuler p = (P.localEuler p).map ι := by
  apply ((P.extend ι).exists_unique_factor p).unique ((P.extend ι).local_spec p)
  intro Q _ _ g hg
  rw [P.euler_extend,P.local_spec p Q g hg]

theorem all_lifts (ι : k →+* K) (p : Nat.Primes) (Q : Ideal (𝓞 L))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p.val : ℤ)})]
    (g : Gal(L/ℚ)) (hg : IsArithFrobAt ℤ g Q) :
    ∃ h : ∀ x ∈ (P.extend ι).fixed (Q.inertia _),
        (P.extend ι).rep g x ∈ (P.extend ι).fixed (Q.inertia _),
      Local.factor (P.extend ι).rep (Q.inertia _) g h = (P.localEuler p).map ι := by
  refine ⟨(P.extend ι).stable _ (Local.frobenius_normalizes Q hg),?_⟩
  rw [← euler_eq,P.euler_extend,P.local_spec p Q g hg]

end
end Level23.LineB.Corner.Piece
