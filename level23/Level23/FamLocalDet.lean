module
public import Level23.FamArithmetic

/-!
The normalized square root of the discriminant detects the parity of
Frobenius at every odd prime away from D. In particular this works
when the reduction of the defining cubic has a repeated root.
-/
@[expose] public section
open NumberField Ideal Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter) {a D : ℤ}

theorem negative_factor (he : a ^ 2 * D = Δ m) : D < 0 := by
  have hn := discriminant_neg m
  unfold discriminant at hn
  have ht : Δ m < 0 := by unfold Δ; exact_mod_cast hn
  exact lt_of_not_ge (fun h => ht.not_ge (he ▸ mul_nonneg (sq_nonneg a) h))

theorem level_mod_eight (he : a ^ 2 * D = Δ m) : D.natAbs % 8 = 7 := by
  have hm : (m.val : ZMod 8)^2 = 1 := by
    obtain ⟨k,hk⟩ := m.property
    rw [hk]
    push_cast
    exact (by decide : ∀ t : ZMod 8, (2*t+1)^2=1) _
  have hx := congrArg (Int.castRingHom (ZMod 8)) he
  rw [map_mul,map_pow,Δ,map_sub,map_mul,map_pow] at hx
  simp only [Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat,hm,mul_one] at hx
  have hh : (D : ZMod 8) = 1 :=
    (by decide : ∀ x y : ZMod 8, x^2*y = 4-27 → y = 1) _ _ hx
  have hd : (D.natAbs : ℤ) = -D := by rw [Int.natCast_natAbs,abs_of_neg (negative_factor m he)]
  have heq : (D.natAbs : ZMod 8) = ((7 : ℕ) : ZMod 8) := by
    rw [← Int.cast_natCast,hd,Int.cast_neg,hh]
    decide
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq

private theorem residue_square (p : ℕ) [Fact p.Prime] {R : Type*} [Field R] [CharP R p]
    (x : R) (hx : x^2 = (D : R)) :
    IsSquare (D : ZMod p) ↔ x^p = x := by
  let j : ZMod p →+* R := ZMod.castHom (m := p) dvd_rfl R
  rw [← Subfield.mem_bot_iff_pow_eq_self R p, ← ZMod.fieldRange_castHom_eq_bot p,
    RingHom.mem_fieldRange]
  constructor
  · rintro ⟨y,hy⟩
    have e : x ^ 2 = (j y) ^ 2 := by rw [hx, ← map_intCast j, hy, map_mul, sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · exact ⟨y,h.symm⟩
    · exact ⟨-y,by rw [map_neg]; exact h.symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,j.injective (by rw [map_intCast,map_mul,hy,← sq,hx])⟩

private theorem normalized_stabilizer (x : 𝓞 (L m)) (ha : (a : L m) * x = d m)
    (ha0 : a ≠ 0) (g : Gal(L m/ℚ)) : g • x = x ↔ g ∈ (E m).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hx y hy
    have hx' : g (x : L m) = (x : L m) := congrArg Subtype.val hx
    have hd : g (d m) = d m := by rw [← ha,map_mul,map_intCast,hx']
    exact IntermediateField.adjoin_induction (motive := fun z _ ↦ g z = z) ℚ
      (by simpa using hd) (fun u ↦ g.commutes u)
      (fun z w _ _ hz hw ↦ by rw [map_add, hz, hw])
      (fun z _ hz ↦ by rw [map_inv₀, hz])
      (fun z w _ _ hz hw ↦ by rw [map_mul, hz, hw]) hy
  · intro h
    have hd : g (d m) = d m := h _ (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    rw [← ha,map_mul,map_intCast] at hd
    exact Subtype.ext (mul_left_cancel₀ (Int.cast_ne_zero.mpr ha0) hd)

attribute [local instance] Ideal.Quotient.field

theorem square_iff_frob_even (he : a ^ 2 * D = Δ m) (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hd : ¬ p ∣ D.natAbs) (Q : Ideal (𝓞 (L m)))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : Gal(L m/ℚ)}
    (hg : IsArithFrobAt ℤ g Q) :
    IsSquare (D : ZMod p) ↔ g ∈ (E m).fixingSubgroup := by
  let _ := char_residue p Q
  obtain ⟨x, _, hx, ha, _⟩ := normalized_generator m he
  let R := Ideal.Quotient.mk Q
  have hxr : R x ^ 2 = (D : (𝓞 (L m)) ⧸ Q) := by rw [← map_pow,hx,map_intCast]
  have ha0 : a ≠ 0 := by
    intro hz
    have hn := discriminant_neg m
    unfold discriminant at hn
    have ht : Δ m < 0 := by unfold Δ; exact_mod_cast hn
    rw [← he,hz] at ht
    norm_num at ht
  rw [residue_square p (R x) hxr,← frob_reduction p Q hg x,← normalized_stabilizer m x ha ha0 g]
  refine ⟨fun h => ?_,fun h => congrArg R h⟩
  have hsq : (g • x)^2 = x^2 := by
    have hx' := congrArg (algebraMap (𝓞 (L m)) (L m)) hx
    rw [map_pow, map_intCast] at hx'
    apply IsFractionRing.injective (𝓞 (L m)) (L m)
    rw [map_pow, map_pow]
    change g (x : L m) ^ 2 = (x : L m) ^ 2
    change (x : L m) ^ 2 = (D : L m) at hx'
    rw [← map_pow, hx', map_intCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h₁|h₁
  · exact h₁
  have h2 : (2 : (𝓞 (L m)) ⧸ Q) ≠ 0 := by
    have hn : ¬ p ∣ 2 := fun hh ↦ hp2
      ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 2)).mp hh)
    simpa using (mt (CharP.cast_eq_zero_iff ((𝓞 (L m)) ⧸ Q) p 2).mp hn)
  have hz : R x = 0 := by
    refine (mul_eq_zero.mp (show (2 : (𝓞 (L m)) ⧸ Q) * R x = 0 from ?_)).resolve_left h2
    change R (g • x) = R x at h
    rw [h₁, map_neg] at h
    linear_combination -h
  exfalso
  apply hd
  rw [← Int.natCast_dvd, ← Ideal.mem_span_singleton,
    Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}),
    show algebraMap ℤ (𝓞 (L m)) D = (D : 𝓞 (L m)) by simp, ← hx,
    ← Ideal.Quotient.eq_zero_iff_mem, map_pow, hz]
  norm_num

open CubicInduction in
theorem code_one_iff_nonsquare (he : a ^ 2 * D = Δ m) (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hd : ¬ p ∣ D.natAbs) :
    code m D p = 1 ↔ ¬ IsSquare (D : ZMod p) := by
  rw [code,dite_eq_left hp.out,ite_eq_right hd]
  by_cases hf : p ∣ (Δ m).natAbs
  · rw [ite_eq_left hf]
    by_cases h : IsSquare (D : ZMod p) <;> simp [h]
  obtain ⟨Q,hQ,hP,g,hg⟩ := exists_prime_frob (K := L m) p
  rw [ite_eq_right hf,← frob_root_count m p hf Q hg,square_iff_frob_even m he p hp2 hd Q hg,mem_E]
  exact (by decide +kernel : ∀ s : S, (Finset.univ.filter (fun i => s i = i)).card = 1 ↔
    ¬ (s = 1 ∨ s = rot ∨ s = rot*rot)) _

end
end Level23.Artin.CubicFamily
