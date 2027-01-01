module
public import Level23.CellGradedSimple
public import Level23.CellTransport

/-! Any simple subspace of a graded representation with arbitrary
multiplicities has a unique weight and one of three distinct Artin types.
The comparison uses its own absolute action, including at bad primes. -/
@[expose] public section
open NumberField Module
open scoped Classical TensorProduct ComplexConjugate
namespace Level23.Cell
noncomputable section
open Artin ArtinMotive Artin.CubicFamily Artin.CubicFamily.Split ArtinExtension Reciprocity
open LineB LineB.Tate Adelic.Uniform

local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    (ρ : Representation k Absolute V)

theorem type_unique {a b : Kind} {M N : Factors} {π ψ : Partner m} {ℓ j : ℕ}
    (h : TwistMatch ρ a M π ℓ j) (g : TwistMatch ρ b N ψ ℓ j) : a = b := by
  let v : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨c,hc,_⟩ := absolute_complex_place v
  have he := (h.conjugation v c hc).symm.trans (g.conjugation v c hc)
  exact Kind.value_injective (Int.cast_injective (α := k) (mul_left_cancel₀
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he))

variable (h : System m) (J : Inducing h.datum)
    (ℓ r : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)

theorem graded_reciprocity (σ : k →+* ℂ) (hk : (Geom.restrict m).ker ≤ ρ.ker)
    (W : Subrepresentation (graded ρ ℓ r i)) (hs : W.toRepresentation.IsIrreducible) :
    ∃! j : Fin (r+1), Supported W j ∧ ∃! d : Kind,
      TwistMatch W.toRepresentation d (artinFactors m (d.slot Qbar))
        (partner h J (d.slot Qbar)) ℓ j.val := by
  obtain ⟨R,hr,_⟩ := quotient_action ρ hk
  have hf : (Set.range ρ).Finite := by
    refine (Set.finite_range R).subset ?_
    rintro _ ⟨g,rfl⟩
    exact ⟨Geom.restrict m g,(DFunLike.congr_fun hr g).symm⟩
  obtain ⟨j,⟨hj,U,hU,⟨e⟩⟩,_⟩ := graded_simple ρ ℓ r i hf W hs
  have hu : (Geom.restrict m).ker ≤ U.toRepresentation.ker := by
    intro g hg
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ g x.val = x.val
    rw [MonoidHom.mem_ker.mp (hk hg)]
    rfl
  obtain ⟨d,a,_⟩ := ArtinExtension.reciprocity h J U.toRepresentation hu hU
  have hb := Transport.transfer e (twisted _ (all_weights _ a) ℓ j.val i σ)
  refine ⟨j,⟨hj,d,hb,fun _ e' => type_unique _ e' hb⟩,?_⟩
  intro t ht
  obtain ⟨b,x,hx⟩ := active_coordinate ρ ℓ r i W hs
  have hb' : b = j := by_contra fun he => hx (hj x b he)
  have ht' : b = t := by_contra fun he => hx (ht.1 x b he)
  exact ht'.symm.trans hb'

omit [CharZero k] in
theorem h0_kernel (m : Parameter) (k : Type) [Field k] :
    (Geom.restrict m).ker ≤ (H m k).ker := by
  intro g hg
  apply LinearMap.ext
  intro x
  funext y
  obtain ⟨s,rfl⟩ := (point m).surjective y
  change x (gal m g⁻¹ (point m s)) = x (point m s)
  rw [point_action,onto,MonoidHom.comp_apply,map_inv,MonoidHom.mem_ker.mp hg,inv_one,map_one,one_mul]

abbrev projectiveModel (m : Parameter) (ℓ r : ℕ) [Fact ℓ.Prime] :=
  graded (H m (PadicAlgCl ℓ)) ℓ r (padicMap ℓ)

theorem projective_reciprocity (W : Subrepresentation (projectiveModel m ℓ r))
    (hs : W.toRepresentation.IsIrreducible) :
    ∃! j : Fin (r+1), Supported W j ∧ ∃! d : Kind,
      TwistMatch W.toRepresentation d (artinFactors m (d.slot Qbar))
        (partner h J (d.slot Qbar)) ℓ j.val := by
  obtain ⟨σ,_⟩ := exists_padicAlgCl_equiv ℓ (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl ℓ))
  exact graded_reciprocity _ h J ℓ r (padicMap ℓ) σ.toRingHom (h0_kernel m _) W hs

end
end Level23.Cell
