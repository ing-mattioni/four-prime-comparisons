module
public import Level23.SplClassify

/-! No duplicates in the list of simple geometric subspaces. Extension
of the coefficient field acts by the given embedding on the slope. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open ArtinMotive
variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]
variable (m : Parameter)

omit [CharZero k] in
theorem graph_parameter {q r : Option k} (h : ∀ x, ∃ y, graph q x = graph r y) :
    q = r := by
  obtain ⟨y,hy⟩ := h (fun _ => 1)
  cases q <;> cases r <;> simp [graph] at hy ⊢
  · have hh := congrFun hy.2 0
    simp [← hy.1] at hh
  · have hh := congrFun hy.1 0
    simp at hh
  · have hh := congrFun hy.2 0
    simpa [← hy.1] using hh

theorem locus_injective : Function.Injective (locus m (k := k)) := by
  intro d e h
  have he := locus_rank m d
  rw [h,locus_rank] at he
  cases d <;> cases e <;> simp [Shape.degree] at he ⊢
  · have hx : assemble m k ((1,0),(0,0)) ∈ locus m (.constants : Shape k) :=
      ⟨1,rfl⟩
    rw [h,mem_alternating] at hx
    simp [decompose] at hx
  · have hx : assemble m k ((0,1),(0,0)) ∈ locus m (.alternating : Shape k) :=
      ⟨1,rfl⟩
    rw [h,mem_constant] at hx
    simp [decompose] at hx
  · rename_i q r
    apply graph_parameter
    intro x
    have hx : assemble m k (graph q x) ∈ locus m (.plane q) := ⟨x,rfl⟩
    rw [h,mem_graph] at hx
    simpa [decompose] using hx

theorem all_simple [IsAlgClosed k] (W : Sub m k) :
    W.toRepresentation.IsIrreducible ↔ ∃! d : Shape k, W = locus m d := by
  constructor
  · intro hs
    obtain ⟨d,h⟩ := Proj.classify W hs
    exact ⟨d,h,fun _ e => locus_injective m (e.symm.trans h)⟩
  rintro ⟨d,rfl,_⟩
  exact locus_simple m d

def Shape.extend (ι : k →+* K) : Shape k → Shape K
  | .constants => .constants
  | .alternating => .alternating
  | .plane q => .plane (q.map ι)

omit [CharZero k] [CharZero K] in
theorem Shape.degree_extend (ι : k →+* K) (d : Shape k) :
    (d.extend ι).degree = d.degree := by cases d <;> rfl

theorem mapped (ι : k →+* K) (d : Shape k) (f : Ω m → k)
    (hf : f ∈ locus m d) : ι ∘ f ∈ locus m (d.extend ι) := by
  cases d with
  | constants =>
    obtain ⟨a,ha⟩ := (mem_constant m _).mp hf
    apply (mem_constant m _).mpr
    exact ⟨ι a,by rw [decompose_natural,ha]; simp [extendBlock,Function.comp_def,funext_iff]⟩
  | alternating =>
    obtain ⟨a,ha⟩ := (mem_alternating m _).mp hf
    apply (mem_alternating m _).mpr
    exact ⟨ι a,by rw [decompose_natural,ha]; simp [extendBlock,Function.comp_def,funext_iff]⟩
  | plane q =>
    obtain ⟨z,hz⟩ := (mem_graph m _ _).mp hf
    apply (mem_graph m _ _).mpr
    refine ⟨ι ∘ z,?_⟩
    rw [decompose_natural,hz]
    cases q <;> simp [graph,extendBlock,Function.comp_def,funext_iff]

theorem change_locus (ι : k →+* K) (d : Shape k) :
    changeCoeffs (locus m d) ι = locus m (d.extend ι) := by
  have hn := ((LineB.Corner.irreducible_iff _).mp (locus_simple m d)).1
  apply eq_of_inclusion _ (locus_simple m _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact mapped m ι d f.val f.property
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  intro hb
  have he : ι ∘ x ∈ (changeCoeffs (locus m d) ι).toSubmodule :=
    Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  rw [hb,Submodule.mem_bot] at he
  exact h0 (funext fun j => ι.injective ((congrFun he j).trans (map_zero ι).symm))

end
end Level23.Artin.CubicFamily.Split
