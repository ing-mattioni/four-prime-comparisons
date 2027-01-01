module
public import Level23.CellUniform

/-! Transport on an arbitrary simple subspace of a graded representation.
The inertial data are attached to the original subspace itself. -/
@[expose] public section
open NumberField Module
open scoped Classical
namespace Level23.Cell.Transport
noncomputable section
open Artin ArtinMotive Artin.CubicFamily Artin.CubicFamily.Split ArtinExtension Reciprocity LineB LineB.Tate

variable {k U W : Type} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {R : Representation k Absolute U} {S : Representation k Absolute W} (e : R.Equiv S)

theorem exchange (g : Absolute) (x : U) : e (R g x) = S g (e x) :=
  LinearMap.congr_fun (e.isIntertwining' g) x

theorem mem (H : Subgroup Absolute) (x : U) :
    e x ∈ Local.inv S H ↔ x ∈ Local.inv R H := by
  simp only [Local.inv,Representation.mem_invariants]
  exact forall_congr' (fun g => by
    change S g.val (e x) = e x ↔ R g.val x = x
    rw [← exchange]
    exact e.injective.eq_iff)

def fixed (H : Subgroup Absolute) : Local.inv R H ≃ₗ[k] Local.inv S H where
  toFun x := ⟨e x.val,(mem e H _).mpr x.property⟩
  invFun x := ⟨e.symm x.val,(mem e H _).mp (by rw [e.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  map_add' x y := Subtype.ext (e.toLinearEquiv.map_add x.val y.val)
  map_smul' c x := Subtype.ext (e.toLinearEquiv.map_smul c x.val)

include e

theorem stability (H : Subgroup Absolute) (g : Absolute)
    (h : ∀ x ∈ Local.inv S H, S g x ∈ Local.inv S H) :
    ∀ x ∈ Local.inv R H, R g x ∈ Local.inv R H := by
  intro x hx
  rw [← mem e,exchange]
  exact h _ ((mem e H _).mpr hx)

variable [FiniteDimensional k U] [FiniteDimensional k W]

theorem restricted (H : Subgroup Absolute) (g : Absolute)
    (h : ∀ x ∈ Local.inv S H, S g x ∈ Local.inv S H) :
    ((R g).restrict (stability e H g h)).charpoly = ((S g).restrict h).charpoly := by
  have he : (fixed e H).conj ((R g).restrict (stability e H g h)) = (S g).restrict h := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (fixed e H).surjective x
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    exact Subtype.ext (exchange e g y.val)
  rw [← (fixed e H).charpoly_conj,he]

variable {m : Parameter}
local instance (m : Parameter) : Algebra (L m) (AlgebraicClosure ℚ) := (Geom.embed m).toAlgebra

omit [FiniteDimensional k U] [FiniteDimensional k W] in
theorem defect (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) (t : ℕ) :
    defectAt (L m) R Q t = defectAt (L m) S Q t :=
  congrArg₂ Nat.sub e.toLinearEquiv.finrank_eq (fixed e _).finrank_eq

omit [FiniteDimensional k U] [FiniteDimensional k W] in
theorem conductor {ℓ N : ℕ} (h : ConductorAt S m ℓ N) : ConductorAt R m ℓ N := by
  refine ⟨h.1,?_⟩
  intro p hp hne Q hQ hpQ
  simpa only [swanAt,exponentAt,defect e] using h.2 p hne Q


omit [FiniteDimensional k U] [FiniteDimensional k W] in
theorem transfer {π : Partner m} {M : Factors} {ℓ j : ℕ} {d : Kind} (h : TwistMatch S d M π ℓ j) :
    TwistMatch R d M π ℓ j := by
  have := h.finite
  have : FiniteDimensional k U := Module.Finite.equiv e.toLinearEquiv.symm
  refine ⟨(CubicProjector.equiv_simple e).mpr h.simple,this,
    e.toLinearEquiv.finrank_eq.trans h.rank,h.comparison,conductor e h.conductor,?_,?_⟩
  · intro σ p hne Q hQ hp
    obtain ⟨hex,hf⟩ := h.local_factors σ p hne Q
    refine ⟨hex,?_⟩
    intro g hg
    obtain ⟨hs,he⟩ := hf g hg
    refine ⟨stability e _ _ hs,?_⟩
    rw [Local.factor,restricted e _ _ hs]
    exact he
  intro v c hc
  rw [trace_agrees e]
  exact h.conjugation v c hc

end
end Level23.Cell.Transport
