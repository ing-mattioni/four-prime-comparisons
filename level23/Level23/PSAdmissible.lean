module
public import Level23.PSCyclic

/-! Compactness of the Borel quotient implies admissibility. A translate
of the distinguished section has an open stabilizer and so does each
finite linear combination of such translates. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Metric
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

local instance admissibleFact (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

theorem finite_cells (U : Subgroup (Mat v)) (h : IsOpen (U : Set (Mat v))) :
    ∃ s : Finset (Mat v), ∀ g : Mat v,
      ∃ (b : Mat v) (x : s) (k : Mat v), b 1 0 = 0 ∧ k ∈ U ∧ g = b * (x.val * k) := by
  let S := (lower '' closedBall (0 : localRing v) 1) ∪
    ((fun x => lower x * weylP v) '' ball (0 : localRing v) 1)
  have hc : IsCompact (ball (0 : localRing v) 1) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (IsUltrametricDist.isClosed_ball _ _) ball_subset_closedBall
  have hS : IsCompact S := ((isCompact_closedBall _ _).image (chart_lower_cont v)).union
    (hc.image ((chart_lower_cont v).mul continuous_const))
  let C (g : Mat v) : Set (Mat v) := (g⁻¹ * ·) ⁻¹' (U : Set (Mat v))
  have ho (g : Mat v) : IsOpen (C g) := h.preimage (continuous_const.mul continuous_id)
  obtain ⟨s,hs⟩ := hS.elim_finite_subcover C ho (by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x,?_⟩
    change x⁻¹ * x ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem)
  refine ⟨s,fun g => ?_⟩
  have H (b y : Mat v) (hb : b 1 0 = 0) (hy : y ∈ S) (he : g = b*y) :
      ∃ (a : Mat v) (x : s) (k : Mat v), a 1 0 = 0 ∧ k ∈ U ∧ g = a * (x.val * k) := by
    obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact ⟨b,⟨x,hx⟩,x⁻¹ * y,hb,hx',by simpa using he⟩
  obtain ⟨b,x,hb,hx⟩ := compact_charts g
  rcases hx with ⟨hx,he⟩ | ⟨hx,he⟩
  · exact H b _ hb (Or.inl ⟨x,by simpa using hx,rfl⟩) he
  · exact H b _ hb (Or.inr ⟨x,by simpa using hx,rfl⟩) he

namespace Param
variable (P : Param v)

def invariants (U : Subgroup (Mat v)) : Submodule ℂ P.smooth where
  carrier := {f | ∀ g u, u ∈ U → f.val (g*u) = f.val g}
  add_mem' := by
    intro f h hf hh g k hk
    exact congrArg₂ (· + ·) (hf g k hk) (hh g k hk)
  zero_mem' := by intro g k _; rfl
  smul_mem' := by
    intro c f hf g k hk
    exact congrArg (c * ·) (hf g k hk)

theorem admissible (U : Subgroup (Mat v)) (h : IsOpen (U : Set (Mat v))) :
    FiniteDimensional ℂ (P.invariants U) := by
  obtain ⟨s,hs⟩ := finite_cells U h
  let T : P.invariants U →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun f x => f.val.val x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine FiniteDimensional.of_injective (V₂ := ↥s → ℂ) T ?_
  intro f g he
  apply Subtype.ext
  apply Subtype.ext
  funext y
  obtain ⟨b,x,k,hb,hk,rfl⟩ := hs y
  have hc : f.val.val x.val = g.val.val x.val := congrFun he x
  rw [f.val.property.2 b hb,g.val.property.2 b hb,f.property _ k hk,g.property _ k hk,hc]

private def smoothOpen : Submodule ℂ (Mat v → ℂ) where
  carrier := {f | ∃ U : Subgroup (Mat v), IsOpen (U : Set (Mat v)) ∧
    ∀ g u, u ∈ U → f (g*u) = f g}
  add_mem' := by
    rintro f h ⟨U,hU,hf⟩ ⟨V,hV,hh⟩
    exact ⟨U ⊓ V,hU.inter hV,fun g k hk => congrArg₂ (· + ·)
      (hf g k hk.1) (hh g k hk.2)⟩
  zero_mem' := ⟨⊤,isOpen_univ,fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨U,hU,hf⟩
    exact ⟨U,hU,fun g k hk => congrArg (c * ·) (hf g k hk)⟩

theorem smooth_open (f : P.smooth) :
    ∃ U : Subgroup (Mat v), IsOpen (U : Set (Mat v)) ∧ f ∈ P.invariants U := by
  have h : P.smooth ≤ smoothOpen (v := v) := by
    rw [← P.standard_cyclic]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    let U := (levelP v).comap (MulAut.conj a⁻¹).toMonoidHom
    have ho : IsOpen (U : Set (Mat v)) := by
      change IsOpen ((fun x => a⁻¹ * x * a⁻¹⁻¹) ⁻¹' (levelP v : Set (Mat v)))
      exact (levelP_open v).preimage ((continuous_const.mul continuous_id).mul continuous_const)
    refine ⟨U,ho,?_⟩
    intro g x hx
    have he := P.standard_right (g*a) _ (show a⁻¹ * x * a⁻¹⁻¹ ∈ levelP v from hx)
    rwa [inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel_right] at he
  exact h f.property

end Param

end
end Level23.Adelic.Principal
