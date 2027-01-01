module
public import Level23.CellArtFinite

/-! Compactness turns a finite congruence lifting property into a
simultaneous congruence at every algebraic integer. -/
@[expose] public section
open NumberField Level23.Artin
open scoped Classical
namespace Level23.LineB.Tate
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Stage" => FiniteGaloisIntermediateField ℚ Qbar

local instance stageNumber (E : Stage) : NumberField E := { to_finiteDimensional := inferInstance }

variable (Q : Ideal (𝓞 Qbar)) (d : ℕ)

theorem integer_lift (F : Stage) (x : 𝓞 Qbar) (h : x.val ∈ F.toIntermediateField) :
    ∃ y : 𝓞 F, algebraMap (𝓞 F) (𝓞 Qbar) y = x := by
  let z : F := ⟨x.val,h⟩
  have hz : IsIntegral ℤ z := (isIntegral_algebraMap_iff (B := Qbar)).mp x.property
  exact ⟨⟨z,hz⟩,RingOfIntegers.ext rfl⟩

theorem closed_congr (x : 𝓞 Qbar) :
    IsClosed {g : Absolute | g • x - x^d ∈ Q} := by
  let F : Stage := FiniteGaloisIntermediateField.adjoin ℚ {x.val}
  obtain ⟨y,hy⟩ := integer_lift F x (FiniteGaloisIntermediateField.subset_adjoin ℚ
    {x.val} (Set.mem_singleton x.val))
  let C := {g : Gal(F/ℚ) | algebraMap (𝓞 F) (𝓞 Qbar) (g • y) - x^d ∈ Q}
  have he : {g : Absolute | g • x - x^d ∈ Q} = restriction F Qbar ⁻¹' C := by
    ext g
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,C,on_integers,hy]
  rw [he]
  exact (Set.toFinite C).isClosed.preimage
    (InfiniteGalois.restrictNormalHom_continuous F.toIntermediateField)

theorem compact_lift (S : Set Absolute) (hS : IsClosed S) (F : Stage)
    (h : ∀ E : Stage, F ≤ E → ∃ g : Absolute, g ∈ S ∧
        ∀ x : 𝓞 E, restriction E Qbar g • x - x^d ∈ Q.under (𝓞 E)) :
    ∃ g : Absolute, g ∈ S ∧ ∀ x : 𝓞 Qbar, g • x - x^d ∈ Q := by
  let C := fun x : 𝓞 Qbar => {g : Absolute | g • x - x^d ∈ Q}
  have hc : (S ∩ ⋂ x, C x).Nonempty := by
    apply hS.isCompact.inter_iInter_nonempty C (closed_congr Q d)
    intro u
    let s := u.image (fun x => x.val)
    let E := F ⊔ FiniteGaloisIntermediateField.adjoin ℚ (s : Set Qbar)
    obtain ⟨g,hg,he⟩ := h E le_sup_left
    refine ⟨g,hg,Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => ?_⟩
    have hm : x.val ∈ E.toIntermediateField :=
      (FiniteGaloisIntermediateField.le_iff _ _).mp
        (show FiniteGaloisIntermediateField.adjoin ℚ (s : Set Qbar) ≤ E from le_sup_right)
        (FiniteGaloisIntermediateField.subset_adjoin ℚ (s : Set Qbar)
          (Finset.mem_image_of_mem _ hx))
    obtain ⟨y,rfl⟩ := integer_lift E x hm
    specialize he y
    rw [Ideal.mem_under,map_sub,map_pow,on_integers] at he
    exact he
  obtain ⟨g,hg,he⟩ := hc
  exact ⟨g,hg,Set.mem_iInter.mp he⟩

end
end Level23.LineB.Tate
