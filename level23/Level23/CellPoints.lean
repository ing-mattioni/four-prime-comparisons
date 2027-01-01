module
public import Level23.CellResidue
public import Level23.CellProjCount

/-! A uniform formula for the rational points of projective space over the
ring of integers of a Galois number field, including the bad fibres. -/
@[expose] public section
open NumberField Ideal
open scoped Classical
namespace Level23.Cell
noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [Finite K] [CharP K p]
    (B : Type) [Field B] [NumberField B] [IsGalois ℚ B]
    (Q : Ideal (𝓞 B)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]

include hp in
theorem count_galois {k : ℕ} (hk : Nat.card K = p^k) :
    Nat.card (𝓞 B →+* K) = if Q.inertiaDeg ℤ ∣ k then
      (IdealSieve.above B p).card * Q.inertiaDeg ℤ else 0 := by
  rw [count_points p K B hk]
  have H (I : ↥(IdealSieve.above B p)) : I.val.inertiaDeg ℤ = Q.inertiaDeg ℤ := by
    obtain ⟨_,_⟩ := IdealSieve.mem_above.mp I.property
    have := Int.ideal_span_isMaximal_of_prime p
    have := residue_max p B I
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) I.val Gal(B/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) Q Gal(B/ℚ)]
  simp only [H,Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
  split <;> simp

abbrev rationalPoints (B : Type) [Field B] [NumberField B] (K : Type) [Field K] (r : ℕ) :=
  (𝓞 B →+* K) × Projective.points K r

theorem projective_card (r : ℕ) {k : ℕ} (hk : Nat.card K = p^k) :
    Nat.card (rationalPoints B K r) =
      Projective.count p (Q.inertiaDeg ℤ) (IdealSieve.above B p).card r k := by
  have := finite_points p K B
  exact Projective.card_product _ K p _ _ r k hk (count_galois p K B Q hk)

end
end Level23.Cell
