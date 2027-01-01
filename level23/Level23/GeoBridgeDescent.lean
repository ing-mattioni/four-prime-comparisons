module
public import Level23.GeoBridgeCycle
public import Level23.GeoBridgeReal

/-! Any irreducible constituent at any coefficient extension is the
realization of one primitive orbit-cycle summand at the base. The
subspace identification is by an explicit equivariant linear equivalence. -/
@[expose] public section
open Level23.ArtinMotive
namespace Level23.LineB.Corner
noncomputable section

variable {G X k K : Type*} [Group G] [Field k] [Field K]
section
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} {τ : Representation K G W}

theorem equiv_iff (e : ρ.Equiv τ) : ρ.IsIrreducible ↔ τ.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule,
    Representation.irreducible_iff_isSimpleModule_asModule]
  exact LinearMap.isSimpleModule_iff_of_bijective
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ τ e.toIntertwiningMap)
    e.toLinearEquiv.bijective

variable {U B : Subrepresentation ρ}

/-- Conjugate idempotents give equivalent subrepresentations. -/
def restrict_equivalence {p q : Module.End K V} (u : Module.End K V)
    (hu : IsUnit u) (hc : ∀ g, Commute u (ρ g)) (he : u * p = q * u)
    (hp : LinearMap.range p = U.toSubmodule) (hq : LinearMap.range q = B.toSubmodule) :
    U.toRepresentation.Equiv B.toRepresentation := by
  have hb := (Module.End.isUnit_iff u).mp hu
  let T : U.toSubmodule →ₗ[K] B.toSubmodule :=
    (u.comp U.toSubmodule.subtype).codRestrict B.toSubmodule (fun x => by
      obtain ⟨z,hz⟩ := (show x.val ∈ LinearMap.range p by rw [hp]; exact x.property)
      rw [← hq]
      refine ⟨u z,?_⟩
      change q (u z) = u x.val
      rw [← hz]
      exact LinearMap.congr_fun he.symm z)
  have ht : Function.Bijective T := by
    constructor
    · intro a b h
      exact Subtype.ext (hb.injective (congrArg Subtype.val h))
    intro y
    obtain ⟨z,hz⟩ := (show y.val ∈ LinearMap.range q by rw [hq]; exact y.property)
    obtain ⟨x,rfl⟩ := hb.surjective z
    refine ⟨⟨p x,by rw [← hp]; exact ⟨x,rfl⟩⟩,Subtype.ext ?_⟩
    exact (LinearMap.congr_fun he x).trans hz
  exact .mk (LinearEquiv.ofBijective T ht)
    (fun g => LinearMap.ext (fun x => Subtype.ext (LinearMap.congr_fun (hc g).eq x.val)))

end

variable [Fintype X] [DecidableEq X] {σ : G →* Equiv.Perm X}

theorem realization [IsAlgClosed k] [CharZero K] (i : k →+* K)
    (U : Subrepresentation (hZero K σ)) :
    ∃ P : Piece σ k, Nonempty (U.toRepresentation.Equiv (P.extend i).rep) ∧
      (U.toRepresentation.IsIrreducible ↔ P.Simple) ∧
      (∃! c : Orbit σ → k, realize σ c = P.p) ∧
      Module.finrank K U.toSubmodule = Module.finrank k P.image := by
  let _ := i.toAlgebra
  obtain ⟨p,q,u,_,hp,_,hq,hqe,hu,huc,he⟩ := Descent.finite_set_descent k U
  let P : Piece σ k := ⟨q,hq,hqe⟩
  let L : Matrix X X K ≃ₐ[K] Module.End K (X → K) := Matrix.toLinAlgEquiv'
  have hc (g : G) : Commute (L u) (hZero K σ g) := by
    have hs : Commute u (action σ K g) := huc g
    have hh := hs.map Matrix.toLinAlgEquiv'
    rw [action,Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'] at hh
    exact hh
  have hh : L u * L p = (P.extend i).op * L u := by
    rw [← map_mul,he,map_mul]
    rfl
  let e : U.toRepresentation.Equiv (P.extend i).rep :=
    restrict_equivalence (U := U) (B := (P.extend i).part) (L u)
      (hu.map L) hc hh hp rfl
  exact ⟨P,⟨e⟩,(equiv_iff e).trans (P.irreducible_extend i),
    full σ P.p P.equivariant,e.toLinearEquiv.finrank_eq.trans (P.rank_extend i)⟩

end
end Level23.LineB.Corner
