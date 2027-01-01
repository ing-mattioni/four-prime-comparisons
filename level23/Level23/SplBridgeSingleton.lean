module
public import Level23.SplBridgeConverse

/-! A trace identity detects a single constituent. Only a bound on the
translate rank of each contribution is needed. Their irreducibility,
orthogonality and pairwise distinctness are not assumptions. -/
@[expose] public section
open Module Representation
namespace Level23.LineB.Character
noncomputable section

variable {k G C : Type*} [Field k] [Group G]

structure TraceBound (χ : G → k) (r : ℕ) : Prop where
  identity : χ 1 = (r : k)
  finite : FiniteDimensional k (translates χ)
  dimension : finrank k (translates χ) ≤ r^2

theorem trace_bound {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) : TraceBound ρ.character (finrank k V) :=
  ⟨char_one ρ,finite ρ,bound ρ⟩

theorem addition (χ ψ : G → k) :
    translates (χ + ψ) ≤ translates χ ⊔ translates ψ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  apply Submodule.mem_sup.mpr
  exact ⟨_,Submodule.subset_span (Set.mem_range_self g),
    _,Submodule.subset_span (Set.mem_range_self g),rfl⟩

theorem sum_bounds (A : Multiset C) (r : C → ℕ) (χ : C → G → k)
    (h : ∀ i ∈ A, TraceBound (χ i) (r i)) :
    (A.map χ).sum 1 = ((A.map r).sum : k) ∧ FiniteDimensional k (translates (A.map χ).sum) ∧
      finrank k (translates (A.map χ).sum) ≤ (A.map fun i => (r i)^2).sum := by
  induction A using Multiset.induction_on with
  | empty =>
    have he : translates (0 : G → k) = ⊥ := by simp [translates]; rfl
    rw [Multiset.map_zero,Multiset.sum_zero,he]
    exact ⟨by simp,inferInstance,by simp⟩
  | cons a A ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    obtain ⟨hi,hf,hd⟩ := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    have hle := addition (χ a) (A.map χ).sum
    let _ := ha.finite
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,
      Multiset.map_cons,Multiset.sum_cons]
    refine ⟨?_,Submodule.finiteDimensional_of_le hle,?_⟩
    · rw [Pi.add_apply,ha.identity,hi,Nat.cast_add]
    exact (Submodule.finrank_mono hle).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add ha.dimension hd))

theorem square_sum (A : Multiset C) (r : C → ℕ) :
    (A.map fun i => (r i)^2).sum ≤ (A.map r).sum ^ 2 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    nlinarith [Nat.zero_le (r a * (A.map r).sum)]

theorem rigid (A : Multiset C) (r : C → ℕ) (hp : ∀ i ∈ A, 0 < r i)
    (hn : 0 < (A.map r).sum)
    (h : (A.map r).sum ^ 2 ≤ (A.map fun i => (r i)^2).sum) :
    A.card = 1 := by
  induction A using Multiset.induction_on with
  | empty => simp at hn
  | cons a A _ =>
    have ha := hp a (Multiset.mem_cons_self _ _)
    by_cases hz : A = 0
    · simp [hz]
    obtain ⟨b,hm⟩ := Multiset.exists_mem_of_ne_zero hz
    obtain ⟨B,hb⟩ := Multiset.exists_cons_of_mem hm
    have hu : 0 < (A.map r).sum := by
      rw [hb,Multiset.map_cons,Multiset.sum_cons]
      have hpos := hp b (Multiset.mem_cons_of_mem hm)
      omega
    simp only [Multiset.map_cons,Multiset.sum_cons] at h
    nlinarith [square_sum A r,Nat.mul_pos ha hu]

theorem singleton {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Nontrivial V] [IsAlgClosed k] [CharZero k] (ρ : Representation k G V) [ρ.IsIrreducible]
    (A : Multiset C) (r : C → ℕ) (χ : C → G → k)
    (hp : ∀ i ∈ A, 0 < r i) (hb : ∀ i ∈ A, TraceBound (χ i) (r i))
    (ht : ρ.character = (A.map χ).sum) :
    (A.map r).sum = finrank k V ∧ A.card = 1 := by
  obtain ⟨he,_,hd⟩ := sum_bounds A r χ hb
  rw [← ht,char_one] at he
  rw [← ht,square_rank ρ] at hd
  have hr := Nat.cast_injective (R := k) he.symm
  refine ⟨hr,rigid A r hp ?_ ?_⟩
  · rw [hr]
    exact finrank_pos
  rwa [hr]

end
end Level23.LineB.Character
