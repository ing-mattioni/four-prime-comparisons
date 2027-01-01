module
public import Level23.UniqArtClass

/-! The quotient action is fixed over the original coefficient field.
The comparison is on its actual tensor extension, at every embedding.
The rational projector also yields an unconditional complex realization
even for fields of coefficients that do not embed into the complex numbers. -/
@[expose] public section
open scoped Classical TensorProduct
namespace Level23.Artin.CubicFamily.Split.ArtinExtension
noncomputable section
open ArtinMotive Representation Reciprocity Adelic.Uniform
local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} {k V : Type} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (ρ : Representation k Absolute V)

structure Corresponds (d : Kind) (M : Factors) (π : Partner m) : Prop where
  model : Nonempty (ρ.Equiv (locus m (d.slot k)).toRepresentation)
  primitive : (d.rational m).Simple
  comparison : Match (locus m (d.slot Qbar))
    ((d.rational m).extend (algebraMap ℚ Qbar)) M π
  finite : FiniteDimensional k V
  rank : Module.finrank k V = π.degree
  simple : ∀ (F : Type) [Field F] [CharZero F] (ι : k →+* F),
    letI := ι.toAlgebra
    (extend F ρ).IsIrreducible ∧ Module.finrank F (F ⊗[k] V) = π.degree
  arithmetic :
    letI := finite
    ∃! R : Representation k Gal(L m/ℚ) V, ρ = R.comp (Geom.restrict m) ∧
      ∀ ι : k →+* ℂ, letI := ι.toAlgebra
        Geom.ArithmeticData (extend ℂ R) M π.conductor π.parities.1 π.parities.2
  automorphic : π.CuspidalUnitary
  global : ∃ v : M.Valid, M.ordinary v = π.Lfun ∧ M.completed v = π.completed

theorem to_quotient [FiniteDimensional k V] {d : Kind} {M : Factors} {π : Partner m}
    (e : ρ.Equiv (locus m (d.slot k)).toRepresentation)
    (R : Representation k Gal(L m/ℚ) V) (hr : ρ = R.comp (Geom.restrict m))
    (hf : Fibre (locus m (d.slot ℂ)) M π) (ι : k →+* ℂ) :
    letI := ι.toAlgebra
    Geom.ArithmeticData (extend ℂ R) M π.conductor π.parities.1 π.parities.2 := by
  let _ := ι.toAlgebra
  obtain ⟨f⟩ := scalar_model ρ e ι
  obtain ⟨S,⟨he,ha⟩,_⟩ := hf
  rw [he,hr] at f
  obtain ⟨T,⟨ht,hT⟩,_⟩ := Geom.descended_data f ha
  have ee : extend ℂ R = T := Geom.quotient_unique ht
  rw [ee]
  exact hT

theorem of_model {d : Kind} {M : Factors} {π : Partner m}
    (hk : (Geom.restrict m).ker ≤ ρ.ker)
    (e : ρ.Equiv (locus m (d.slot k)).toRepresentation)
    (a : Match (locus m (d.slot Qbar)) ((d.rational m).extend (algebraMap ℚ Qbar)) M π) :
    Corresponds ρ d M π := by
  have hd : FiniteDimensional k V := Module.Finite.equiv e.toLinearEquiv.symm
  have rank := e.toLinearEquiv.finrank_eq
  have rank' := a.rank
  rw [locus_rank] at rank rank'
  have r : Module.finrank k V = π.degree :=
    rank.trans ((show (d.slot k).degree = (d.slot Qbar).degree by cases d <;> rfl).trans rank')
  refine ⟨⟨e⟩,preferred_simple m _,a,hd,r,?_,?_,a.automorphic,
    ⟨a.valid,a.ordinary _,a.completed _⟩⟩
  · intro F _ _ ι
    let _ := ι.toAlgebra
    obtain ⟨f⟩ := scalar_model ρ e ι
    exact ⟨(CubicProjector.equiv_simple f).mpr (locus_simple m _),Module.finrank_baseChange.trans r⟩
  obtain ⟨R,hr,hu⟩ := quotient_action ρ hk
  have hf := a.arithmetic (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom
  rw [change_locus,Kind.natural] at hf
  exact ⟨R,⟨hr,to_quotient ρ e R hr hf⟩,fun S hS => hu S hS.1⟩


theorem reciprocity (h : System m) (J : Inducing h.datum) (ρ : Representation k Absolute V)
    (hk : (Geom.restrict m).ker ≤ ρ.ker) (hs : ρ.IsIrreducible) :
    ∃! d : Kind, Corresponds ρ d (artinFactors m (d.slot Qbar)) (partner h J (d.slot Qbar)) := by
  obtain ⟨d,⟨e⟩,hu⟩ := classify ρ hk hs
  exact ⟨d,of_model ρ hk e (match_locus h J _ _ d.realized),fun t ht => hu t ht.model⟩

end
end Level23.Artin.CubicFamily.Split.ArtinExtension
