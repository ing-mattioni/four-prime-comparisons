module
public import Level23.CellPoints
public import Level23.CellShift
public import Level23.CellProjZeta
public import Level23.CellProjProduct

/-! Local zeta factors defined by point counts of the model over ℤ. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split Reciprocity

def cells (r : ℕ) (D : Factors) : Factors where
  poly p := ∏ j ∈ Finset.range (r+1), (tate D j).poly p
  scale s := ∏ j ∈ Finset.range (r+1), (tate D j).scale s

variable (m : Parameter) (p : Nat.Primes) (r : ℕ)

def pointCount (k : ℕ) : ℕ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Nat.card (rationalPoints (L m) (GaloisField p.val k) r)

theorem local_polynomial (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p.val : ℤ)})] :
    (cells r (splittingFactors m)).poly p =
      Projective.polynomial p.val (Q.inertiaDeg ℤ) (IdealSieve.above (L m) p.val).card r := by
  have : Fact p.val.Prime := ⟨p.property⟩
  simp only [cells,tate,splittingFactors,prime_product m p.val Q,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,pow_comp,sub_comp,one_comp,
    X_comp,Projective.polynomial]

open PowerSeries in
theorem local_zeta :
    Projective.localZeta (pointCount m p r) *
      ((cells r (splittingFactors m)).poly p : ℂ⟦X⟧) = 1 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨Q,hQ,hp',_⟩ := exists_prime_frob (K := L m) p.val
  rw [local_polynomial m p r Q]
  have hc : Projective.localZeta (pointCount m p r) =
      Projective.localZeta (Projective.count p.val (Q.inertiaDeg ℤ)
        (IdealSieve.above (L m) p.val).card r) := by
    refine Projective.localZeta_congr fun k hk => ?_
    exact projective_card p.val (GaloisField p.val k) (L m) Q r (GaloisField.card p.val k hk.ne')
  rw [hc]
  exact Projective.zeta _ _ _ _ (Ideal.inertiaDeg_pos Q ℤ)

open PowerSeries in
theorem unique_local :
    ∃! D : Polynomial ℂ, Projective.localZeta (pointCount m p r) * (D : ℂ⟦X⟧) = 1 := by
  have h := local_zeta m p r
  refine ⟨_,h,?_⟩
  intro D hD
  have hn := left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  exact Polynomial.coe_injective ℂ (mul_left_cancel₀ hn (hD.trans h.symm))

end
end Level23.Cell
