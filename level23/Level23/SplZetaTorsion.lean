module
public import Level23.SplZetaLocal
public import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! No extra roots of unity occur in these normal closures. The
unramified primes 3 and 5 give complementary torsion bounds. -/
@[expose] public section
open NumberField NumberField.Units Ideal
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section

theorem torsion_bound {K : Type} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (hr : Q.ramificationIdx ℤ = 1) :
    torsionOrder K ∣ p ^ Q.inertiaDeg ℤ - 1 := by
  rw [Ideal.pow_inertiaDeg p Q]
  apply NumberField.torsionOrder_dvd_absNorm_sub_one' (Ideal.ramificationIdx_eq_one_iff.mp hr)
  change Nat.card (ℤ ⧸ Q.under ℤ) ≠ 2
  rwa [← Q.over_def (Ideal.span {(p : ℤ)}),Int.card_ideal_quot]

variable (m : Parameter)

theorem code_three : code m (disc m) 3 = 0 ∨ code m (disc m) 3 = 3 := by
  have hn : ¬ 3 ∣ (Δ m).natAbs := by
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,Δ]
    push_cast
    exact (by decide : ∀ x : ZMod 3, 4 - 27 * x^2 ≠ 0) _
  have hd : ¬ 3 ∣ (disc m).natAbs := by
    obtain ⟨a,he,_⟩ := normalized_discr m
    rw [← he,Int.natAbs_mul] at hn
    exact fun h => hn (dvd_mul_of_dvd_right h _)
  have he : code m (disc m) 3 = rootsMod m 3 := by
    rw [code,dite_eq_left (by decide),ite_eq_right hd,ite_eq_right hn]
  rw [he,rootsMod]
  have aux : ∀ y : ZMod 3, let n := (Finset.univ.filter (fun x : ZMod 3 => x^3-x-y=0)).card
      n = 0 ∨ n = 3 := by decide +kernel
  exact aux _

theorem splitting_torsion : torsionOrder (L m) = 2 := by
  have h₃ : torsionOrder (L m) ∣ 26 := by
    obtain ⟨Q,hQ,hP,_⟩ := exists_prime_frob (K := L m) 3
    have hc := code_three m
    rcases splitting_type m 3 Q with ⟨_,hr,hf,_⟩|⟨hc',_⟩|⟨hc',_⟩|⟨_,hr,hf,_⟩
    · have h := torsion_bound 3 (by decide) Q hr
      rw [hf] at h
      exact h
    · omega
    · omega
    · have h := torsion_bound 3 (by decide) Q hr
      rw [hf] at h
      exact dvd_trans h (by decide)
  have hn : ¬ 5 ∣ (Δ m).natAbs := by
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,Δ]
    push_cast
    exact (by decide : ∀ x : ZMod 5, 4 - 27 * x^2 ≠ 0) _
  have hd : ¬ 5 ∣ (disc m).natAbs := by
    obtain ⟨a,he,_⟩ := normalized_discr m
    rw [← he,Int.natAbs_mul] at hn
    exact fun h => hn (dvd_mul_of_dvd_right h _)
  apply Nat.dvd_antisymm _ (even_iff_two_dvd.mp (even_torsionOrder (L m)))
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨Q,hQ,hP,_⟩ := exists_prime_frob (K := L m) 5
  have hc : code m (disc m) 5 ≠ 2 := by
    intro he
    exact hd ((det_zero m (disc m) 5).mp (by rw [detTerm,ite_eq_left he]))
  rcases splitting_type m 5 Q with ⟨_,hr,hf,_⟩|⟨_,hr,hf,_⟩|⟨hc',_⟩|⟨_,hr,hf,_⟩
  · have h := torsion_bound 5 (by decide) Q hr
    rw [hf] at h
    exact Nat.dvd_gcd h₃ h
  · have h := torsion_bound 5 (by decide) Q hr
    rw [hf] at h
    exact Nat.dvd_gcd h₃ h
  · exact (hc hc').elim
  · have h := torsion_bound 5 (by decide) Q hr
    rw [hf] at h
    exact Nat.dvd_gcd h₃ h

end
end Level23.Artin.CubicFamily.Split
