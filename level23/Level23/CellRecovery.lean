module
public import Level23.CellGeneral
public import Level23.CellProjRecover

/-! A finite criterion for equality of Euler polynomials, recovering
the residue-degree multiset even at ramified primes. -/
@[expose] public section
open NumberField PowerSeries
open scoped Classical
namespace Level23.Cell.General
noncomputable section

variable (B : Type) [Field B] [NumberField B] (B' : Type) [Field B'] [NumberField B']
  (p : Nat.Primes) (r : ℕ)

def degrees : Multiset ℕ :=
  Finset.univ.val.map (degree B p)

theorem weighted_rank :
    ∑ I : primes B p, I.val.ramificationIdx ℤ * degree B p I = Module.finrank ℚ B := by
  let P := Ideal.span {(p.val : ℤ)}
  have : Fact p.val.Prime := ⟨p.property⟩
  have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p.val
  let e : P.primesOver (𝓞 B) ≃ primes B p :=
    Equiv.subtypeEquivRight fun _ => IdealSieve.mem_above.symm
  let _ := Fintype.ofEquiv _ e.symm
  rw [← RingOfIntegers.rank,← Ideal.sum_ramification_inertia_eq_finrank P]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

theorem degree_bound (d : ℕ) (hd : d ∈ degrees B p) : 0 < d ∧ d ≤ Module.finrank ℚ B := by
  obtain ⟨I,_,rfl⟩ := Multiset.mem_map.mp hd
  refine ⟨degree_pos B p I,?_⟩
  have : Fact p.val.Prime := ⟨p.property⟩
  have := residue_max p.val B I
  rw [← weighted_rank B p]
  exact (Nat.le_mul_of_pos_left _ (I.val.ramificationIdx_pos ℤ)).trans
    (Finset.single_le_sum (f := fun J : primes B p => J.val.ramificationIdx ℤ * degree B p J)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ I))

theorem point_mass (k : ℕ) (hk : 0 < k) :
    pointCount B p r k = Projective.mass (degrees B p) k *
      ∑ j ∈ Finset.range (r+1), (p.val^k)^j := by
  rw [count_degrees B p r k hk,Projective.mass,degrees,Multiset.map_map]
  rfl

def bound : ℕ := max (Module.finrank ℚ B) (Module.finrank ℚ B')

theorem finite_test :
    (∀ k, 0 < k → k ≤ bound B B' → pointCount B p r k = pointCount B' p r k) ↔
      degrees B p = degrees B' p := by
  constructor
  · intro h
    refine Projective.recover_multiset (bound B B') (fun d hd => ?_) (fun d hd => ?_) ?_
    · exact (degree_bound B p d hd).imp_right fun hl => hl.trans (le_max_left _ _)
    · exact (degree_bound B' p d hd).imp_right fun hl => hl.trans (le_max_right _ _)
    intro k hk hle
    have he := h k hk hle
    rw [point_mass B p r k hk,point_mass B' p r k hk] at he
    have hp : 0 < ∑ j ∈ Finset.range (r+1), (p.val^k)^j := by
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,by simp,?_⟩
      simp
    exact Nat.eq_of_mul_eq_mul_right hp he
  · intro h k hk _
    rw [point_mass B p r k hk,point_mass B' p r k hk,h]

theorem denominator_iff :
    denominator B p r = denominator B' p r ↔ degrees B p = degrees B' p := by
  constructor
  · intro h
    have he := local_zeta B p r
    rw [h] at he
    have hn := right_ne_zero_of_mul (he.symm ▸ one_ne_zero)
    have hz := mul_right_cancel₀ hn (he.trans (local_zeta B' p r).symm)
    exact (finite_test B B' p r).mp fun k hk _ => Projective.zeta_injective hz k hk
  · intro h
    have hz : Projective.localZeta (pointCount B p r) =
        Projective.localZeta (pointCount B' p r) := by
      refine Projective.localZeta_congr fun k hk => ?_
      rw [point_mass B p r k hk,point_mass B' p r k hk,h]
    apply (unique_denominator B' p r _).mp
    rw [← hz]
    exact local_zeta B p r

theorem finite_polynomial :
    denominator B p r = denominator B' p r ↔
      ∀ k, 0 < k → k ≤ bound B B' → pointCount B p r k = pointCount B' p r k :=
  (denominator_iff B B' p r).trans (finite_test B B' p r).symm

end
end Level23.Cell.General
