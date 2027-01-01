module
public import Level23.UniSimple
public import Level23.UniPSEuler
public import Level23.UniCellSimple
public import Level23.PlaceTopology

/-! Identification of each finite cyclic factor with the Hilbert
completion of normalized induction, and of its smooth part with the
entire induced representation in either orientation. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform.Form
noncomputable section
variable {D : Datum} (B : Form D) (v : Place) (P : @Param v (D.spec v))

theorem local_coefficient (g : G (localRing v)) :
    letI := D.spec v
    inner ℂ B.pure (B.π (embedP v g) B.pure) = P.coeff g := by
  let _ := D.spec v
  apply (B.mixed v (B.local_pure v) (B.local_pure v)).unique P.spherical _ g
  rw [P.coeff_one,map_one,map_one]
  change inner ℂ B.pure B.pure = 1
  rw [inner_self_eq_norm_sq_to_K,B.norm_pure]
  simp

theorem finite_match :
    letI := D.spec v
    ∃! U : P.H ≃ₗᵢ[ℂ] B.subspace (embedP v), U P.unit = B.unit (embedP v) ∧
      ∀ g x, U (P.π g x) = B.subaction (embedP v) g (U x) := by
  let _ := D.spec v
  exact B.sub_equivalence _ P.π P.unit P.total (fun g => (B.local_coefficient v P g).symm)

theorem finite_irreducible (W : Submodule ℂ (B.subspace (embedP v)))
    (hc : IsClosed (W : Set (B.subspace (embedP v))))
    (hw : ∀ g x, x ∈ W → B.subaction (embedP v) g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let _ := D.spec v
  let Q := D.parameter v
  obtain ⟨U,⟨_,hu⟩,_⟩ := B.finite_match v Q
  exact B.sub_irreducible _ Q.π Q.irreducible U hu W hc hw

theorem finite_continuous : Continuous (fun t : G (localRing v) × B.subspace (embedP v) =>
    B.subaction (embedP v) t.1 t.2) := B.subaction_continuous _ (embedP_cont v)

theorem smooth_match (s : Bool) :
    letI := D.spec v
    SmoothModel (B.subaction (embedP v)) (P.ordered s).1 (P.ordered s).2 := by
  let _ := D.spec v
  obtain ⟨U,⟨_,hu⟩,_⟩ := B.finite_match v P
  exact P.transport _ U hu s

theorem ramified_match (hv : prime v ∣ D.N) :
    SmoothModel (B.subaction (embedP v)) 1 (D.localω v) ∧
    SmoothModel (B.subaction (embedP v)) (D.localω v) 1 := by
  let _ := D.spec v
  let Q := D.parameter v
  obtain ⟨h₁,h₂⟩ := Q.ramified hv
  have he := And.intro (B.smooth_match v Q false) (B.smooth_match v Q true)
  simp only [Param.ordered,Bool.false_eq_true,ite_false,ite_true,h₁,h₂] at he
  exact he

end
end Level23.Adelic.Uniform.Form
