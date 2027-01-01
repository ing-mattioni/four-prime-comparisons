module
public import Level23.CellArtGeneral

/-! Any prescribed Frobenius in a finite Galois quotient lifts to an
absolute Frobenius over a fixed prime. -/
@[expose] public section
open NumberField Level23.Artin
open scoped Classical
namespace Level23.LineB.Tate
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Qbar]
  (Q : Ideal (𝓞 Qbar))

theorem descend_frob {g : Absolute} (hg : IsArithFrobAt ℤ g Q) :
    IsArithFrobAt ℤ (restriction F Qbar g) (Q.under (𝓞 F)) := by
  intro x
  rw [Ideal.under_under]
  exact descend F Qbar Q _ (g := g) hg x

omit [NumberField F] [IsGalois ℚ F] in
theorem prime_over (W : Ideal (𝓞 F)) [W.IsPrime] :
    ∃ Q : Ideal (𝓞 Qbar), Q.IsPrime ∧ Q.under (𝓞 F) = W := by
  obtain ⟨⟨Q,hQ,hW⟩⟩ := W.nonempty_primesOver (S := 𝓞 Qbar)
  exact ⟨Q,hQ,hW.over.symm⟩

variable [Q.IsPrime] (p : ℕ) [Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]

include p in
theorem lift_frob (s : Gal(F/ℚ)) (hs : IsArithFrobAt ℤ s (Q.under (𝓞 F))) :
    ∃ g : Absolute, IsArithFrobAt ℤ g Q ∧ restriction F Qbar g = s := by
  obtain ⟨a,ha⟩ := frob_exists Q p
  have hh := IsArithFrobAt.mul_inv_mem_inertia hs (descend_frob F Q ha)
  rw [← inertia_surj F Q] at hh
  obtain ⟨b,hb,hba⟩ := hh
  refine ⟨b*a,?_,by rw [map_mul,hba,inv_mul_cancel_right]⟩
  intro x
  change (b * a) • x - _ ∈ Q
  rw [mul_smul,← sub_add_sub_cancel _ (a • x)]
  exact Q.add_mem (Ideal.mem_inertia.mp hb _) (ha x)

include p in
omit [IsGalois ℚ F] in
theorem maximal_under : (Q.under (𝓞 F)).IsMaximal := by
  have : (Q.under (𝓞 F)).LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.LiesOver.tower_bot Q _ _
  have hn := Ideal.ne_bot_of_liesOver_of_ne_bot
    (show Ideal.span {(p : ℤ)} ≠ ⊥ by simp [(Fact.out : p.Prime).ne_zero]) (Q.under (𝓞 F))
  exact Ideal.IsPrime.isMaximal inferInstance hn

end
end Level23.LineB.Tate
