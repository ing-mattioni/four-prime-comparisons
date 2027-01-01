module
public import Level23.IdelicEuler

/-!
# Frobenius comparison without a global reciprocity assumption

The principal classes and the split primes in K/D agree. At every place of D
the arithmetic Frobenius and its inverse are identified as an unordered pair
with the two orientations of the ideal-class map.
-/
@[expose] public section
open NumberField Ideal OMA.P_mo_398280_R1_H4
open scoped nonZeroDivisors Classical
namespace Level23.Artin.CubicInduction
noncomputable section

attribute [local instance] Ideal.Quotient.field

theorem relativeFrob_action (U : FinitePlaceD) (i : Fin 3)
    (Q : Ideal (𝓞 K)) [hm : Q.IsMaximal] [hp : Q.LiesOver U.asIdeal] :
    reduced Q (perm (relativeFrob U).val i) = reduced Q i ^ U.asIdeal.absNorm := by
  have : Finite ((𝓞 K) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot U.ne_bot Q)
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 D) Gal(K/D) Q
  rw [relativeFrob_eq U Q hσ, reduced, root_action, reduced, ← map_pow, Ideal.Quotient.eq]
  have h := hσ (root i)
  rw [← Q.over_def U.asIdeal] at h
  exact h

theorem relativeFrob_one_of_fixed (U : FinitePlaceD)
    (hfix : ∃ i, perm (relativeFrob U).val i = i) : relativeFrob U = 1 :=
  Subtype.ext (eq_one_of_fixed_letter perm perm_bij.1 H card_H (relativeFrob U).property hfix)

theorem relativeFrob_split (U : FinitePlaceD) (p : Nat.Primes) [h : Fact p.val.Prime]
    (hp : p.val ≠ 23) (hb : below U = p) (hn : U.asIdeal.absNorm = p.val) :
    relativeFrob U = 1 ↔ UClass U = 1 := by
  obtain ⟨Q,hQ,hpQ,σ,hσ⟩ := frob_above U
  have : U.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := by
    rw [← hb]
    exact Int.liesOver_span_absNorm _
  have := Ideal.LiesOver.trans Q U.asIdeal (Ideal.span {(p.val : ℤ)})
  let _ := char_residue p.val Q
  have hf := reduced_inj hp Q
  have he : (Finset.univ.filter (fun i => perm (relativeFrob U).val i = i)).card =
      rootCount p.val :=
    frob_count p.val (reduced Q) hf (cubic_roots_of_injective _ hf (reduced_eq Q))
      _ (fun i => (relativeFrob_action U i Q).trans (by rw [hn]))
  rw [UClass,principal_iff_rootCount (Idelic.prime D U) hn hp, ← he]
  constructor
  · intro hu
    rw [hu, Subgroup.coe_one, map_one]
    simp
  · intro hcard
    have hh : 0 < (Finset.univ.filter (fun i => perm (relativeFrob U).val i = i)).card :=
      by rw [hcard]; decide
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hh
    exact relativeFrob_one_of_fixed U ⟨i,(Finset.mem_filter.mp hi).2⟩

theorem relativeFrob_23 (U : FinitePlaceD) (hb : (below U).val = 23)
    (hn : U.asIdeal.absNorm = 23) : relativeFrob U = 1 := by
  obtain ⟨Q,hQ,hpQ,σ,hσ⟩ := frob_above U
  have : U.asIdeal.LiesOver (Ideal.span {(23 : ℤ)}) := by
    have hl : U.asIdeal.LiesOver (Ideal.span {((below U).val : ℤ)}) := Int.liesOver_span_absNorm _
    rw [hb] at hl
    exact hl
  have := Ideal.LiesOver.trans Q U.asIdeal (Ideal.span {(23 : ℤ)})
  let _ := char_residue 23 Q
  obtain ⟨i,hi⟩ := common_fixed_point (reduced Q) (reduced_eq Q)
    (by simpa [reduced] using congrArg (Ideal.Quotient.mk Q) sum_roots)
  apply relativeFrob_one_of_fixed
  exact ⟨i,hi _ (.inl (fun j => (relativeFrob_action U j Q).trans (by rw [hn])))⟩

theorem relativeFrob_inert (U : FinitePlaceD) (p : Nat.Primes) [Fact p.val.Prime]
    (hχ : chi23Val p.val = -1) (hb : below U = p) (hn : U.asIdeal.absNorm = p.val^2) :
    relativeFrob U = 1 := by
  have hp : p.val ≠ 23 := fun h => (by
    rw [h] at hχ
    exact (by decide : chi23Val ((23:ℕ) : ZMod 23) ≠ -1) hχ)
  have hs : ¬ IsSquare (-23 : ZMod p.val) := by
    intro hs
    rw [character_iff hp, ite_eq_left hs] at hχ
    norm_num at hχ
  obtain ⟨Q,hQ,hpQ,σ,hσ⟩ := frob_above U
  have : U.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := by
    rw [← hb]
    exact Int.liesOver_span_absNorm _
  have := Ideal.LiesOver.trans Q U.asIdeal (Ideal.span {(p.val : ℤ)})
  let _ := char_residue p.val Q
  have : Finite ((𝓞 K) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot U.ne_bot Q)
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ G Q
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ((frob_fixed hp Q hg).trans
    (inert_prime hs).1 |>.symm ▸ (by decide : 0 < (1:ℕ)))
  have he := frob_action p.val Q hg i
  rw [(Finset.mem_filter.mp hi).2] at he
  apply relativeFrob_one_of_fixed
  refine ⟨i, reduced_inj hp Q ?_⟩
  rw [relativeFrob_action, hn, sq, pow_mul, ← he, ← he]

theorem relativeFrob_principal (U : FinitePlaceD) :
    relativeFrob U = 1 ↔ UClass U = 1 := by
  let p := below U
  have hb : below U = p := rfl
  let _ : Fact p.val.Prime := ⟨p.property⟩
  rcases decomposition p with ⟨h,V,hv,hn,hi⟩|⟨h,V,hv,hn,hi⟩|⟨h,V,W,_,hv,hn,hm,_⟩
  · have he := (hv U).mp hb
    subst V
    exact iff_of_true (relativeFrob_inert U p h hb hn) (UClass_span U hi)
  · have he := (hv U).mp hb
    subst V
    exact iff_of_true (relativeFrob_23 U ((congrArg Subtype.val hb).trans h) (hn.trans h))
      (UClass_ramified p U hi)
  · have hp : p.val ≠ 23 := fun he => (by
      rw [he] at h
      exact (by decide : chi23Val ((23:ℕ) : ZMod 23) ≠ 1) h)
    apply relativeFrob_split U p hp hb
    rcases (hv U).mp hb with rfl|rfl <;> assumption

theorem frob_orientation (U : FinitePlaceD) :
    relativeFrob U = oriented (UClass U) ∨ relativeFrob U = oriented (UClass U)⁻¹ := by
  by_cases hu : UClass U = 1
  · left
    rw [hu,map_one]
    exact (relativeFrob_principal U).mpr hu
  obtain ⟨x,hx⟩ := oriented.surjective (relativeFrob U)
  rw [← hx]
  have hn : x ≠ 1 := fun h => hu ((relativeFrob_principal U).mp
    (hx.symm.trans (by rw [h,map_one])))
  rcases class_cases x with he|he|he
  · exact (hn he).elim
  · rcases class_cases (UClass U) with he'|he'|he'
    · exact (hu he').elim
    · left; rw [he,he']
    · right; rw [he,he',inv_inv]
  · rcases class_cases (UClass U) with he'|he'|he'
    · exact (hu he').elim
    · right; rw [he,he']
    · left; rw [he,he']

theorem frob_unordered (U : FinitePlaceD) (x : ℂ) :
    (1 - frobValue orientedHecke U * x) * (1 - frobValue (orientedHecke ^ 2) U * x) =
    (1 - chi (relativeFrob U) * x) * (1 - (chi ^ 2) (relativeFrob U) * x) := by
  rw [orientedHecke, ← map_pow (Idelic.classCharacter D), frobValue_class, frobValue_class,
      MonoidHom.pow_apply, MonoidHom.pow_apply]
  have hv : orientedChi (UClass U) = chi (oriented (UClass U)) := rfl
  rcases frob_orientation U with he|he
  · rw [he,hv]
  · have hi : (UClass U)⁻¹ = (UClass U)^2 := by
      apply mul_left_cancel (a := UClass U)
      rw [mul_inv_cancel, ← pow_succ', UClass_three]
    rw [he,hi,map_pow,map_pow,hv, ← pow_mul, show 2*2=3+1 by rfl, pow_succ _ 3,
      show chi (oriented (UClass U)) ^ 3 = 1 by rw [← map_pow, ← map_pow, UClass_three, map_one, map_one],
      one_mul, mul_comm]

/-- An unramified character is fixed by its value at a single uniformizer over 2. -/
theorem determine_at_two (ξ η : Idelic.C D →ₜ* ℂ)
    (hξ : Idelic.Unramified D ξ) (hη : Idelic.Unramified D η)
    (he : frobValue ξ placeTwo = frobValue η placeTwo) : ξ = η := by
  obtain ⟨ψ,rfl⟩ := Idelic.exists_classCharacter D hξ
  obtain ⟨φ,rfl⟩ := Idelic.exists_classCharacter D hη
  rw [frobValue_class,frobValue_class] at he
  change ψ (ClassGroup.mk0 P) = φ (ClassGroup.mk0 P) at he
  apply congrArg (Idelic.classCharacter D)
  apply MonoidHom.ext
  intro c
  rcases class_cases c with rfl|rfl|rfl
  · rw [map_one,map_one]
  · exact he
  · have hi : (ClassGroup.mk0 P)⁻¹ = (ClassGroup.mk0 P)^2 := by
      apply mul_left_cancel (a := ClassGroup.mk0 P)
      rw [mul_inv_cancel, ← pow_succ']
      exact (UClass_three placeTwo).symm
    rw [hi,map_pow,map_pow,he]

/-- Reduction to existence of an idelic character realizing the oriented
Frobenius values. This reduction itself does not assume global reciprocity. -/
theorem exact_reciprocity_iff :
    (∀ U : FinitePlaceD, oriented (UClass U) = relativeFrob U) ↔
    ∃ ξ : Idelic.C D →ₜ* ℂ, Idelic.Unramified D ξ ∧
      ∀ U : FinitePlaceD, frobValue ξ U = chi (relativeFrob U) := by
  constructor
  · intro h
    refine ⟨orientedHecke,orientedHecke_unramified,fun U => ?_⟩
    rw [orientedHecke, frobValue_class, ← h]
    rfl
  · rintro ⟨ξ,hu,h⟩
    have he : ξ = orientedHecke := by
      apply determine_at_two ξ orientedHecke hu orientedHecke_unramified
      rw [h, orientedHecke, frobValue_class, ← oriented_P]
      rfl
    subst ξ
    intro U
    apply chi_faithful
    exact (frobValue_class orientedChi U).symm.trans (h U)

end
end Level23.Artin.CubicInduction
