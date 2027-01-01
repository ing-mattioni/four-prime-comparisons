module
public import Level23.SplBridgeParity
public import Level23.SplBridgeChange
public import Level23.SplBridgeConjugate

/-! The two real parities of an Artin piece are independent both of the
archimedean embedding of the Galois field and of the realization field. -/
@[expose] public section
open NumberField Module
open scoped ComplexConjugate
namespace Level23.LineB.Corner.Piece
noncomputable section

variable {X k L : Type*} [Field k] [CharZero k]
  [Fintype X] [DecidableEq X] [Field L] [NumberField L] [IsGalois ℚ L]
  {σ : Gal(L/ℚ) →* Equiv.Perm X} (P : Piece σ k)

theorem real_places :
    ∃ c : Gal(L/ℚ), c*c = 1 ∧ ∀ u : L →ₐ[ℚ] ℂ,
      ∃ a : Gal(L/ℚ), ∀ x, u (MulAut.conj a c x) = conj (u x) := by
  let v : L →+* ℂ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨d,hd⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    v (ComplexEmbedding.conjugate v) (RingHom.ext_rat _ _)
  let c := d.symm
  have hc (x : L) : v (c x) = conj (v x) := DFunLike.congr_fun hd x
  refine ⟨c,AlgEquiv.ext fun x => v.injective ?_,?_⟩
  · change v (c (c x)) = v x
    rw [hc,hc,starRingEnd_self_apply]
  intro u
  obtain ⟨a,ha⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    v u.toRingHom (RingHom.ext_rat _ _)
  have he (x : L) : u x = v (a.symm x) := (DFunLike.congr_fun ha x).symm
  refine ⟨a,fun x => ?_⟩
  rw [he,he,MulAut.conj_apply]
  change v (a.symm (a (c (a.symm x)))) = _
  rw [AlgEquiv.symm_apply_apply,hc]

theorem all_parities :
    ∃ a b : ℕ, a+b = P.degree ∧
      ∀ u : L →ₐ[ℚ] ℂ, ∃ d : Gal(L/ℚ), (∀ x, u (d x) = conj (u x)) ∧
        ∀ (K : Type*) [Field K] [CharZero K] (ι : k →+* K),
          ((P.extend ι).rep d).charpoly =
            (Polynomial.X-1)^a * (Polynomial.X+1)^b := by
  obtain ⟨c,hc,hu⟩ := real_places (L := L)
  let I := Subgroup.zpowers c
  let a := finrank k (P.fixed I)
  have ha : a ≤ P.degree := (P.fixed I).finrank_le
  refine ⟨a,P.degree-a,Nat.add_sub_of_le ha,?_⟩
  intro u
  obtain ⟨g,hg⟩ := hu u
  let d := MulAut.conj g c
  have hd : d*d = 1 := by unfold d; rw [← map_mul,hc,map_one]
  have hi : finrank k (P.fixed (Subgroup.zpowers d)) = a := by
    have H := (Local.invConj P.rep I g).finrank_eq
    unfold Local.inv I at H
    rw [MonoidHom.map_zpowers] at H
    exact H.symm
  refine ⟨d,hg,?_⟩
  intro K _ _ ι
  have hi' : finrank K (Local.inv (P.extend ι).rep (Subgroup.zpowers d)) = a :=
    (P.fixed_extend _ ι).trans hi
  rw [Local.parity (P.extend ι).rep d hd,hi',P.rank_extend ι]

end
end Level23.LineB.Corner.Piece
