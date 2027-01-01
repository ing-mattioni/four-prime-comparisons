module
public import Level23.Rank127Tower

/-! On each Artin piece the tower comparison is equivalent to the
untwisted input for the same partner. The exponents of its real factors
are recovered uniquely and cannot be changed in the passage to the tower. -/
@[expose] public section
open NumberField Module Polynomial Level23.Artin Level23.Reciprocity Level23.Cell
open scoped Classical ComplexConjugate
namespace Level23.LineB.Rank127
noncomputable section

open Corner
local notation "Qbar" => AlgebraicClosure ℚ

theorem positive_multiplicity (a b : ℕ) :
    rootMultiplicity 1 ((X - 1)^a * (X + 1)^b : ℂ[X]) = a := by
  have hr : ¬IsRoot ((X + 1)^b : ℂ[X]) 1 := by
    rw [IsRoot,eval_pow,eval_add,eval_X,eval_one]
    exact pow_ne_zero _ (by norm_num)
  have hn : ((X + 1)^b : ℂ[X]) ≠ 0 := fun h => hr (by rw [h]; simp)
  have he := rootMultiplicity_mul_X_sub_C_pow (a := 1) (n := a) hn
  rw [C_1,rootMultiplicity_eq_zero hr,zero_add,mul_comm] at he
  exact he

variable (A : Catalogue)
  (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
  {Y k : Type} [Field k] [NumberField k]
  [Fintype Y] [DecidableEq Y] {σ : Gal(F/ℚ) →* Equiv.Perm Y}
  (P : Piece σ k) (u : k →+* ℂ)
  {a b : ℕ} {π : A.Object}

omit [IsGalois ℚ F] [NumberField k] in
theorem parities_unique (hp : Parities F P a b) {c d : ℕ}
    (h : c + d = finrank ℂ (P.extend u).image)
    (hc : ∀ v : F →ₐ[ℚ] ℂ, ∃ t : Gal(F/ℚ), (∀ x, v (t x) = conj (v x)) ∧
      ((P.extend u).rep t).charpoly = (X-1)^c * (X+1)^d) :
    c = a ∧ d = b := by
  let v : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨t,ht,he⟩ := hc v
  obtain ⟨t',ht',he'⟩ := hp.arch v
  have heq : t = t' := AlgEquiv.ext fun x => v.injective ((ht x).trans (ht' x).symm)
  subst t'
  have ha := congrArg (rootMultiplicity (1 : ℂ)) (he.symm.trans (he' ℂ u))
  rw [positive_multiplicity,positive_multiplicity] at ha
  have hd : c+d = a+b := (h.trans (P.rank_extend u)).trans hp.rank.symm
  rw [ha] at hd
  exact ⟨ha,Nat.add_left_cancel hd⟩

variable [Algebra F Qbar]

theorem tower_iff (hp : Parities F P a b) :
    Tower A F P u a b π ↔ WeightZero A (P.extend u).rep π := by
  refine ⟨?_,fun h => tower A F P u h hp⟩
  intro ht
  have he := ht.finite 0
  rw [factors_eq] at he
  have hz (D : Factors) : tate D 0 = D := by simp [tate]
  rw [hz,hz] at he
  refine ⟨ht.cusp,ht.dim.trans (P.rank_extend u).symm,?_,?_,?_⟩
  · intro p
    have : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨Q,hQ,hq,g,hg⟩ := exists_prime_frob (K := F) p.val
    obtain ⟨hs,hh⟩ := P.all_lifts u p Q g hg
    exact ⟨Q,hQ,hq,g,hg,hs,hh.trans (congrArg (fun D : Factors => D.poly p) he)⟩
  · intro e _ h
    rw [ht.level]
    apply congrArg conductor
    funext p
    have : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨Q,hQ,hq,_⟩ := exists_prime_frob (K := F) p.val
    rw [← valuation_at F P p Q,← P.exponent_complex Q u]
    exact h p Q
  intro c d h hc
  obtain ⟨rfl,rfl⟩ := parities_unique F P u hp h hc
  rw [ht.level]
  exact (congrArg Factors.scale he).symm

end
end Level23.LineB.Rank127
