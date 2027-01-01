module
public import Level23.SplBridgeTests

/-! A rank n character can be tested at at most n⁴+1 elements, independently
of how many pieces are proposed. A dense set of conjugacy classes suffices
when both sides of the comparison are continuous class functions. -/
@[expose] public section
open Module Representation
namespace Level23.LineB.Character
noncomputable section

variable {k G V C : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Nontrivial V] (ρ : Representation k G V) [ρ.IsIrreducible]

theorem finite_test :
    ∃ s : Fin (finrank k V ^ 2) → G, Function.Injective s ∧
      ∀ (A : Multiset C) (r : C → ℕ) (χ : C → G → k),
      (∀ i ∈ A, 0 < r i) → (∀ i ∈ A, TraceBound (χ i) (r i)) →
      ρ.character 1 = (A.map χ).sum 1 →
      (∀ i j, ρ.character (s i * s j) = (A.map χ).sum (s i * s j)) →
      (A.map r).sum = finrank k V ∧ A.card = 1 := by
  obtain ⟨s,hsi,hm⟩ := probes ρ
  refine ⟨s,hsi,?_⟩
  intro A r χ hp hb h1 hg
  obtain ⟨he,hf,hd⟩ := sum_bounds A r χ hb
  rw [← h1,char_one] at he
  have hr := Nat.cast_injective (R := k) he.symm
  refine ⟨hr,rigid A r hp ?_ ?_⟩
  · rw [hr]
    exact finrank_pos
  rw [hr]
  exact (hm _ hf hg).trans hd

section
variable [TopologicalSpace G] [TopologicalSpace k] [T2Space k] {ι : Type*}

omit [FiniteDimensional k V] [IsAlgClosed k] [CharZero k] [Nontrivial V]
    [ρ.IsIrreducible] in
theorem agree_dense (ψ : G → k) (s : ι → G)
    (hd : DenseRange (fun z : ι × G => z.2 * s z.1 * z.2⁻¹))
    (hρ : Continuous ρ.character) (hc : Continuous ψ)
    (hi : ∀ g h, ψ (h * g * h⁻¹) = ψ g)
    (he : ∀ i, ρ.character (s i) = ψ (s i)) : ρ.character = ψ := by
  apply hd.equalizer hρ hc
  funext z
  simp only [Function.comp_apply,char_conj,hi,he]

theorem dense_test (A : Multiset C) (r : C → ℕ) (χ : C → G → k)
    (hp : ∀ i ∈ A, 0 < r i) (hb : ∀ i ∈ A, TraceBound (χ i) (r i))
    (s : ι → G) (hd : DenseRange (fun z : ι × G => z.2 * s z.1 * z.2⁻¹))
    (hρ : Continuous ρ.character) (hc : Continuous (A.map χ).sum)
    (hi : ∀ g h, (A.map χ).sum (h * g * h⁻¹) = (A.map χ).sum g)
    (he : ∀ i, ρ.character (s i) = (A.map χ).sum (s i)) :
    (A.map r).sum = finrank k V ∧ A.card = 1 :=
  singleton ρ A r χ hp hb (agree_dense ρ _ s hd hρ hc hi he)

end
end
end Level23.LineB.Character
