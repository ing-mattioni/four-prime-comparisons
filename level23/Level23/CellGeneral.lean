module
public import Level23.CellPoints
public import Level23.CellProjProduct

/-! Local zeta functions of projective space over arbitrary rings of integers,
without any normality or good reduction hypothesis. -/
@[expose] public section
open NumberField PowerSeries
open scoped Classical
namespace Level23.Cell.General
noncomputable section

variable (B : Type) [Field B] [NumberField B] (p : Nat.Primes) (r : ℕ)

def pointCount (k : ℕ) : ℕ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Nat.card (rationalPoints B (GaloisField p.val k) r)

abbrev primes := ↥(IdealSieve.above B p.val)

def degree (I : primes B p) := I.val.inertiaDeg ℤ

theorem degree_pos (I : primes B p) : 0 < degree B p I := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have := residue_max p.val B I
  exact Ideal.inertiaDeg_pos I.val ℤ

def denominator : Polynomial ℂ :=
  ∏ I : primes B p, ∏ j ∈ Finset.range (r+1),
    (1 - (Polynomial.C ((p.val : ℂ)^j) * Polynomial.X) ^ degree B p I)

theorem count_degrees (k : ℕ) (hk : 0 < k) :
    pointCount B p r k =
      (∑ I : primes B p, if degree B p I ∣ k then degree B p I else 0) *
      ∑ j ∈ Finset.range (r+1), (p.val^k)^j := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have hc := GaloisField.card p.val k hk.ne'
  rw [pointCount,rationalPoints,Nat.card_prod,Projective.card_points,count_points p.val _ B hc,hc]
  rfl

theorem local_zeta :
    Projective.localZeta (pointCount B p r) * (denominator B p r : ℂ⟦X⟧) = 1 := by
  have h := Projective.Denominator.prod (Finset.univ : Finset (primes B p)) _ _
    (fun I => Projective.denominator p.val (degree B p I) 1 r (degree_pos B p I))
  have hc : Projective.localZeta (pointCount B p r) =
      Projective.localZeta (fun k => ∑ I : primes B p,
        Projective.count p.val (degree B p I) 1 r k) := by
    refine Projective.localZeta_congr fun k hk => ?_
    simp only [count_degrees B p r k hk,Finset.sum_mul,Projective.count,one_mul]
  rw [hc]
  change _ * Polynomial.coeToPowerSeries.ringHom (denominator B p r) = 1
  rw [denominator,map_prod]
  simpa only [Projective.polynomial,pow_one,Polynomial.coeToPowerSeries.ringHom_apply] using h.zeta

theorem unique_denominator (D : Polynomial ℂ) :
    Projective.localZeta (pointCount B p r) * (D : ℂ⟦X⟧) = 1 ↔ D = denominator B p r := by
  have h := local_zeta B p r
  constructor
  · intro hD
    have hn := left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
    exact Polynomial.coe_inj.mp (mul_left_cancel₀ hn (hD.trans h.symm))
  · rintro rfl
    exact h

end
end Level23.Cell.General
