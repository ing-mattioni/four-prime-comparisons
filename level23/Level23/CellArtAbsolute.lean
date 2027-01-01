module
public import Level23.CellArtCompact

/-! Absolute inertia and arithmetic Frobenius, across all finite fields
inside the algebraic closure, including all ramified primes. -/
@[expose] public section
open NumberField Level23.Artin
open scoped Classical
namespace Level23.LineB.Tate
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Stage" => FiniteGaloisIntermediateField ℚ Qbar
attribute [local instance] stageNumber

variable (F : IntermediateField ℚ Qbar) [NumberField F] [IsGalois ℚ F]
  (Q : Ideal (𝓞 Qbar)) [Q.IsPrime]

theorem inertia_absolute :
    (Q.inertia Absolute).map (restriction F Qbar) = (Q.under (𝓞 F)).inertia Gal(F/ℚ) := by
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    have hh := descend F Qbar Q 1 (g := g)
      (fun x => by rw [pow_one]; exact Ideal.mem_inertia.mp hg x)
    exact Ideal.mem_inertia.mpr fun x => by simpa only [pow_one] using hh x
  intro t ht
  let S := {g : Absolute | restriction F Qbar g = t}
  have hs : IsClosed S := isClosed_eq
    (InfiniteGalois.restrictNormalHom_continuous F) continuous_const
  suffices hh : ∃ g : Absolute, g ∈ S ∧ ∀ x : 𝓞 Qbar, g • x - x^1 ∈ Q by
    obtain ⟨g,hg,he⟩ := hh
    exact ⟨g,Ideal.mem_inertia.mpr fun x => by simpa only [pow_one] using he x,hg⟩
  apply compact_lift Q 1 S hs (.mk F)
  intro E hE
  have fl : F ≤ E.toIntermediateField := hE
  algebraize [Subsemiring.inclusion fl]
  have : IsScalarTower F E Qbar := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have he := finite_inertia F E (Q.under (𝓞 E))
  rw [Ideal.under_under] at he
  rw [← he] at ht
  obtain ⟨s,hs',hst⟩ := ht
  obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) Qbar s
  refine ⟨g,?_,?_⟩
  · exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply F E g).trans
      ((congrArg (restriction F E) hg).trans hst)
  intro x
  rw [pow_one, show restriction E Qbar g = s from hg]
  exact Ideal.mem_inertia.mp hs' x

variable (p : ℕ) [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]

include p in
theorem frob_exists : ∃ g : Absolute, IsArithFrobAt ℤ g Q := by
  have hm : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← Ideal.over_def Q (Ideal.span {(p : ℤ)}),Int.card_ideal_quot]
  suffices hh : ∃ g : Absolute, g ∈ Set.univ ∧ ∀ x : 𝓞 Qbar, g • x - x^p ∈ Q by
    obtain ⟨g,_,hg⟩ := hh
    exact ⟨g,fun x => by rw [hm]; exact hg x⟩
  apply compact_lift Q p Set.univ isClosed_univ ⊥
  intro E _
  let W := Q.under (𝓞 E)
  have : W.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.tower_bot Q _ _
  have hn : W ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (show Ideal.span {(p : ℤ)} ≠ ⊥ by simp [hp.out.ne_zero]) W
  have : Finite ((𝓞 E) ⧸ W) := Ring.HasFiniteQuotients.finiteQuotient hn
  obtain ⟨s,hs⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(E/ℚ) W
  obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) Qbar s
  refine ⟨g,Set.mem_univ _,fun x => ?_⟩
  rw [show restriction E Qbar g = s from hg]
  exact Ideal.Quotient.eq.mp ((frob_reduction p W hs x).trans (map_pow _ _ _).symm)

end
end Level23.LineB.Tate
