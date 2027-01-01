module
public import Level23.CellArtPackage
public import Level23.ComplexPlace

/-! Complex conjugation on the same ℓ-adic representations as at
finite places. Each Tate power multiplies the involution by its sign. -/
@[expose] public section
open NumberField Level23.Artin Module Polynomial
open scoped Classical ComplexConjugate
namespace Level23.LineB.Tate
noncomputable section

open Corner
local notation "Qbar" => AlgebraicClosure ℚ

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem cyclo_conj (v : Qbar →ₐ[ℚ] ℂ) {c : Absolute} (hc : ∀ x, v (c x) = conj (v x)) :
    (cyclo ℓ c).val = -1 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro i
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar (ℓ^i)
  have he : c ζ * ζ = 1 := by
    apply v.injective
    change v (c ζ * ζ) = v 1
    have hu : v ζ ^ (ℓ^i) = 1 := by rw [← map_pow,hζ.pow_eq_one,map_one]
    rw [map_mul,hc,← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hu (NeZero.ne _)),
      inv_mul_cancel₀ ((_root_.map_ne_zero v).mpr (hζ.ne_zero (NeZero.ne _))),map_one]
  have hm : c ζ = ζ ^ ((cyclo ℓ c).val.toZModPow i).val :=
    cyclotomicCharacter.spec ℓ c.toRingEquiv ζ hζ.pow_eq_one
  rw [hm,← pow_succ,hζ.pow_eq_one_iff_dvd,← ZMod.natCast_eq_zero_iff,
     Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one] at he
  rw [map_neg,map_one]
  exact eq_neg_of_add_eq_zero_left he

theorem power_conj (j : ℕ) {K : Type*} [Field K] (i : ℤ_[ℓ] →+* K)
    (v : Qbar →ₐ[ℚ] ℂ) {c : Absolute} (hc : ∀ x, v (c x) = conj (v x)) :
    power ℓ j i c = (-1 : K)^j := by
  rw [power,MonoidHom.pow_apply]
  change i (cyclo ℓ c).val ^ j = _
  rw [cyclo_conj ℓ v hc,map_neg,map_one]

theorem reverse_powers {K : Type*} [Field K] (a b : ℕ) :
    (((X-1)^a * (X+1)^b : K[X])).reverse = (1-X)^a * (1+X)^b := by
  have hp (f : K[X]) (n : ℕ) : (f^n).reverse = f.reverse^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,← C_1,reverse_C]
    | succ n ih => rw [pow_succ,pow_succ,reverse_mul_of_domain,ih]
  have hx : (X : K[X]).reverse = 1 := by
    have hh := reverse_mul_X (C (1 : K))
    rw [reverse_C,C_1,one_mul] at hh
    exact hh
  have h₁ := reverse_add_C X (-1 : K)
  have h₂ := reverse_add_C X (1 : K)
  rw [hx,natDegree_X,pow_one,map_neg,map_one,neg_one_mul,← sub_eq_add_neg,← sub_eq_add_neg] at h₁
  rw [hx,natDegree_X,pow_one,map_one,one_mul] at h₂
  rw [reverse_mul_of_domain,hp,hp,h₁,h₂]

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Qbar]
  {Y k : Type*} [Field k] [NumberField k]
  [Fintype Y] [DecidableEq Y] {σ : Gal(F/ℚ) →* Equiv.Perm Y}
  (P : Piece σ k)

theorem real_twist :
    ∃ a b : ℕ, a+b = P.degree ∧ ∀ v : Qbar →ₐ[ℚ] ℂ,
      ∃ c : Absolute, (∀ x, v (c x) = conj (v x)) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime]
          (ι : k →+* AlgebraicClosure ℚ_[ℓ]) (j : ℕ),
          (adic F P j ℓ ι c).charpoly.reverse =
            (1 - C ((-1)^j) * X)^a * (1 + C ((-1)^j) * X)^b := by
  obtain ⟨a,b,hab,h⟩ := P.all_parities
  refine ⟨a,b,hab,fun v => ?_⟩
  let u := v.comp (IsScalarTower.toAlgHom ℚ F Qbar)
  obtain ⟨t,ht,he⟩ := h u
  obtain ⟨c,hc,_⟩ := absolute_complex_place v
  have hr : restriction F Qbar c = t := by
    apply AlgEquiv.ext
    intro x
    apply u.injective
    exact (congrArg v (AlgEquiv.restrictNormal_commutes c F x)).trans ((hc _).trans (ht x).symm)
  refine ⟨c,hc,?_⟩
  intro l _ ι j
  change (power l j (padicMap l) c • (P.extend ι).rep (restriction F Qbar c)).charpoly.reverse = _
  rw [hr,power_conj l j _ v hc,restricted_scale,he _ ι,reverse_powers,mul_comp,pow_comp,pow_comp,
    sub_comp,add_comp,X_comp,one_comp]

end
end Level23.LineB.Tate
