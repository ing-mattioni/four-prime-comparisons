module
public import Level23.SplZetaCount

/-! Quadratic resolvent. The determinant character is read off from
Frobenius on the fixed field, with value zero at a ramified prime. -/
@[expose] public section
open NumberField Ideal Polynomial Level23.IdealSieve
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open CubicInduction

variable (m : Parameter) (p : ℕ) [hp : Fact p.Prime]

theorem quadratic_det {I : Ideal (𝓞 (E m))} (hi : I ∈ above (E m) p) :
    detTerm m (disc m) p =
      if I.ramificationIdx ℤ = 1 then (if I.inertiaDeg ℤ = 1 then 1 else -1) else 0 := by
  obtain ⟨Q,hQ,hq,hP⟩ := local_above m p hi
  obtain ⟨a,he,hs⟩ := normalized_discr m
  have hc : I.ramificationIdx ℤ = 1 ↔ Q.inertia Gal(L m/ℚ) = ⊥ := by
    rw [← local_card m I Q,Subgroup.card_eq_one]
  simp only [hc]
  by_cases hu : Q.inertia Gal(L m/ℚ) = ⊥
  · have hd : ¬ p ∣ (disc m).natAbs := mt (ramified_iff_factor m he hs p Q).mpr
      (not_not.mpr hu)
    have : Finite ((𝓞 (L m)) ⧸ Q) :=
      Ring.HasFiniteQuotients.finiteQuotient (Ideal.IsMaximal.ne_bot_of_isIntegral_int Q)
    obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L m/ℚ) Q
    have hf : I.inertiaDeg ℤ = 1 ↔ g ∈ (E m).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      constructor
      · intro hf x hx
        exact Prime.fixes_of_degree_one p hi Q hu hg hf ⟨x,hx⟩
      intro hx
      exact Prime.degree_one_of_fixes p hi Q hg (fun x => hx _ x.property)
    simp only [ite_eq_left hu,hf,mem_E,detTerm,Prime.code_fixed m p hd Q hg]
    have aux : ∀ s : S,
        let a := (Finset.univ.filter (fun i => s i = i)).card
        (if a = 2 then 0 else if a = 1 then -1 else (1:ℤ)) =
          if s = 1 ∨ s = rot ∨ s = rot * rot then 1 else -1 := by decide +kernel
    exact aux _
  rw [ite_eq_right hu,det_zero]
  exact (ramified_iff_factor m he hs p Q).mp hu

theorem quadratic_ideal_factor :
    (∏ I ∈ above (E m) p, (1 - X ^ I.inertiaDeg ℤ : ℤ[X])) =
      (1-X)*(1-C (detTerm m (disc m) p)*X) := by
  rcases quadratic_above (quadratic m) p with
    ⟨I,hset,hr,hf⟩|⟨I,hset,hr,hf,_⟩|⟨I,J,hset,hij,hr,hf,hf',_⟩
  · have hi : I ∈ above (E m) p := by simp [hset]
    rw [quadratic_det m p hi,hset,Finset.prod_singleton,hr,hf]
    norm_num
  · have hi : I ∈ above (E m) p := by simp [hset]
    rw [quadratic_det m p hi,hset,Finset.prod_singleton,hr,hf]
    norm_num
    ring
  · have hi : I ∈ above (E m) p := by simp [hset]
    rw [quadratic_det m p hi,hset,Finset.prod_pair hij,hr,hf,hf']
    norm_num

end
end Level23.Artin.CubicFamily.Split
