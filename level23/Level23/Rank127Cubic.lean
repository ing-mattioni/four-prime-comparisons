module
public import Level23.Rank127Theorem

/-! A concrete instance independent of the general strong Artin input.
The catalogue contains the actual two characters and the GL₂ model
from the cubic family, with their own automorphic factors. -/
@[expose] public section
open NumberField Module Polynomial Level23.Artin Level23.Reciprocity
open scoped Classical ComplexConjugate
namespace Level23.LineB.Rank127
noncomputable section

open Corner CubicFamily CubicFamily.Split CubicFamily.Split.ArtinExtension Adelic.Uniform
local notation "Qbar" => AlgebraicClosure ℚ

def cubic (m : Parameter) : Catalogue where
  Object := Partner m
  unitaryCusp := Partner.CuspidalUnitary
  rank := Partner.degree
  level π := π.conductor
  data := Partner.factors
  valid π _ := π.valid

variable {m : Parameter} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (R : Representation ℂ Gal(L m/ℚ) V)

theorem cubic_weights (π : Partner m) : π.parities.1 + π.parities.2 = π.degree := by
  cases π with
  | inherited w => cases w <;> rfl
  | quadratic _ => rfl

theorem of_cubic_data (π : Partner m) (hd : finrank ℂ V = π.degree)
    (h : Geom.ArithmeticData R π.factors π.conductor π.parities.1 π.parities.2) :
    WeightZero (cubic m) R π := by
  refine ⟨π.unitary,hd.symm,?_,?_,?_⟩
  · intro p
    have : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨Q,hQ,hq,g,hg⟩ := exists_prime_frob (K := L m) p.val
    obtain ⟨hs,he⟩ := h.finite p Q g hg
    exact ⟨Q,hQ,hq,g,hg,hs,he⟩
  · intro e _ he
    symm
    apply conductor_cast e π.conductor h.conductor.1
    intro p
    have : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨Q,hQ,hq,_⟩ := exists_prime_frob (K := L m) p.val
    exact (he p Q).symm.trans (h.conductor.2 p.val Q).2.symm
  intro a b hab ha
  let v : L m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨t,ht,he⟩ := ha v
  obtain ⟨t',ht',he'⟩ := h.parity v
  have heq : t = t' := AlgEquiv.ext fun x => v.injective ((ht x).trans (ht' x).symm)
  subst t'
  have hu := congrArg (rootMultiplicity (1 : ℂ)) (he.symm.trans he')
  rw [positive_multiplicity,positive_multiplicity] at hu
  rw [hd,← cubic_weights π,hu] at hab
  rw [hu,Nat.add_left_cancel hab]
  change π.factors.scale = scale (π.conductor : ℝ) _ _
  rw [h.completion]
  funext s
  simp [scaleOf,scale,gamma]

variable (h : System m) (J : Inducing h.datum)

include h J in
theorem cubic_zero (hs : R.IsIrreducible) :
    ∃ π : Partner m, WeightZero (cubic m) R π := by
  let r : Representation ℂ Absolute V := R.comp (Geom.restrict m)
  have hk : (Geom.restrict m).ker ≤ r.ker := by
    intro g hg
    rw [MonoidHom.mem_ker,show r g = R (Geom.restrict m g) from rfl,MonoidHom.mem_ker.mp hg,map_one]
  have hi : r.IsIrreducible := by
    have eq : Tate.twist R (Geom.restrict m) 1 = r := by
      apply MonoidHom.ext
      intro g
      change (1 : ℂ) • R (Geom.restrict m g) = R (Geom.restrict m g)
      rw [one_smul]
    rw [← eq]
    exact (Tate.twist_irreducible_iff _ _ _ (Geom.restrict_surjective m)).mpr hs
  obtain ⟨d,⟨e⟩,_⟩ := classify r hk hi
  obtain ⟨S,⟨he,ha⟩,_⟩ := fibre h J (d.slot ℂ)
  have hr := e.toLinearEquiv.finrank_eq
  rw [locus_rank,same_degree h J] at hr
  rw [he] at e
  obtain ⟨T,⟨ht,hT⟩,_⟩ := Geom.descended_data e ha
  have et : R = T := Geom.quotient_unique ht
  rw [← et,Split.factors_eq h J] at hT
  exact ⟨_,of_cubic_data R _ hr hT⟩

local instance (m : Parameter) : Algebra (L m) Qbar := (Geom.embed m).toAlgebra

include h J in
theorem cubic_power {Y k : Type} [Field k] [NumberField k] [Fintype Y] [DecidableEq Y]
    {σ : Gal(L m/ℚ) →* Equiv.Perm Y} (P : Piece σ k) (u : k →+* ℂ)
    (hs : (P.extend u).Simple) :
    ∃ (π : Partner m) (a b : ℕ), WeightZero (cubic m) (P.extend u).rep π ∧
      Tower (cubic m) (L m) P u a b π := by
  obtain ⟨π,hz⟩ := cubic_zero _ h J ((P.extend u).irreducible.mpr hs)
  obtain ⟨a,b,hp⟩ := parities_exist (L m) P
  exact ⟨π,a,b,hz,tower (cubic m) (L m) P u hz hp⟩

end
end Level23.LineB.Rank127
