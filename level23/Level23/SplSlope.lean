module
public import Level23.SplProjector

/-! Exact field of definition of a particular mixed plane, as opposed
to its isomorphism class. No algebraic closure hypothesis on either field. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open ArtinMotive
variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]

omit [CharZero k] [CharZero K] in
theorem slope_recovered (ι : k →+* K) {x : Blocks k} (hn : x ≠ 0) {t : K}
    {v : Plane K} (h : extendBlock ι x = graph (some t) v) : t ∈ Set.range ι := by
  have ha := congrArg (fun z : Blocks K => z.1.1) h
  have hb := congrArg (fun z : Blocks K => z.1.2) h
  have hc := congrArg (fun z : Blocks K => z.2.1) h
  have hd := congrArg (fun z : Blocks K => z.2.2) h
  change ι x.1.1 = 0 at ha
  change ι x.1.2 = 0 at hb
  change ι ∘ x.2.1 = v at hc
  change ι ∘ x.2.2 = t • v at hd
  subst v
  have hne : x.2.1 ≠ 0 := by
    intro he
    apply hn
    refine Prod.ext (Prod.ext (ι.injective (ha.trans (map_zero ι).symm))
      (ι.injective (hb.trans (map_zero ι).symm))) (Prod.ext he ?_)
    funext j
    apply ι.injective
    have hh := congrFun hd j
    simpa [he] using hh
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine ⟨x.2.2 i / x.2.1 i,?_⟩
  have hv : ι (x.2.2 i) = t * ι (x.2.1 i) := congrFun hd i
  have hi' : ι (x.2.1 i) ≠ 0 := (map_ne_zero ι).mpr hi
  rw [map_div₀,hv,mul_div_cancel_right₀ _ hi']

theorem descends_iff (m : Parameter) (ι : k →+* K) (t : K) :
    (∃ Q : Cycle m k, (Q.extend ι).part = locus m (.plane (some t))) ↔ t ∈ Set.range ι := by
  constructor
  · rintro ⟨Q,hQ⟩
    have hn : Q.image ≠ ⊥ := by
      intro he
      have hd := Q.rank_extend ι
      rw [he,finrank_bot] at hd
      change Module.finrank K (Q.extend ι).part.toSubmodule = 0 at hd
      rw [hQ,locus_rank] at hd
      contradiction
    obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hmem : ι ∘ x ∈ (changeCoeffs Q.part ι).toSubmodule :=
      Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
    rw [Q.extend_part,hQ] at hmem
    obtain ⟨v,hv⟩ := (mem_graph m (some t) _).mp hmem
    rw [decompose_natural] at hv
    exact slope_recovered ι (fun hz => h0 ((decompose m k).injective
      (hz.trans (map_zero (decompose m k)).symm))) hv
  · rintro ⟨a,rfl⟩
    refine ⟨preferred m (.plane (some a)),?_⟩
    rw [preferred_extend,preferred_part]
    rfl

theorem nonrational_example (m : Parameter) :
    (locus m (.plane (some Complex.I))).toRepresentation.IsIrreducible ∧
    ¬ ∃ Q : Cycle m ℚ, (Q.extend (algebraMap ℚ ℂ)).part =
      locus m (.plane (some Complex.I)) := by
  refine ⟨locus_simple m _,?_⟩
  rw [descends_iff]
  rintro ⟨a,ha⟩
  have hh := congrArg Complex.im ha
  norm_num at hh

end
end Level23.Artin.CubicFamily.Split
