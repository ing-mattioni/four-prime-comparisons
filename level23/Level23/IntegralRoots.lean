module
public import Level23.Cubic

@[expose] public section

/-!
The actual splitting field and its integral roots. We transport the root
labels used for the complex Galois action back to the splitting field.
The discriminant computation adapts the calculation in Cubic.lean.
-/
open Polynomial OMA.S_mo_317088 NumberField

namespace Level23.Artin
noncomputable section

abbrev K := cubic.SplittingField
abbrev G := Gal(K/ℚ)
abbrev S := Equiv.Perm (Fin 3)

instance numberK : NumberField K := NumberField.of_module_finite ℚ K
instance galoisK : IsGalois ℚ K :=
  IsGalois.of_separable_splitting_field OMA_Helpers.irr.separable

def label : cubic.rootSet ℂ ≃ Fin 3 := Fintype.equivFinOfCardEq OMA_Helpers.card3

def perm : G →* S := label.permCongrHom.toMonoidHom.comp act

theorem perm_bij : Function.Bijective perm := label.permCongr.bijective.comp OMA_Helpers.bij

def roots : Fin 3 ≃ cubic.rootSet K :=
  label.symm.trans (Gal.rootsEquivRootsAux cubic ℂ).symm

theorem root_eq (i : Fin 3) : (roots i : K)^3 - (roots i : K) - 1 = 0 := by
  have h := (mem_rootSet.mp (roots i).property).2
  simpa [cubic] using h

def root (i : Fin 3) : 𝓞 K :=
  ⟨roots i, X^3 - X - 1, by rw [sub_sub]; apply monic_X_pow_sub; compute_degree!, by simpa using root_eq i⟩

theorem root_eq_int (i : Fin 3) : root i ^ 3 - root i - 1 = 0 := by
  apply Subtype.ext
  exact root_eq i

theorem root_inj : Function.Injective root := by
  intro i j h
  exact roots.injective (Subtype.ext (congrArg (fun x : 𝓞 K ↦ (x : K)) h))

theorem root_action (g : G) (i : Fin 3) : root (perm g i) = g • root i := by
  apply Subtype.ext
  change (roots (label (act g (label.symm i))) : K) = g (roots i)
  simp only [roots, Equiv.trans_apply, Equiv.symm_apply_apply]
  have aux (σ : cubic.Gal) (x : cubic.rootSet ℂ) :
      (Gal.rootsEquivRootsAux cubic ℂ).symm (act σ x) =
        σ • (Gal.rootsEquivRootsAux cubic ℂ).symm x :=
    (Gal.rootsEquivRootsAux cubic ℂ).symm_apply_apply _
  exact congrArg (fun x : cubic.rootSet K ↦ (x : K)) (aux g (label.symm i))

private theorem pair (i j : Fin 3) (h : i ≠ j) :
    root i ^ 2 + root i * root j + root j ^ 2 = 1 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (root_inj.ne h))
  linear_combination root_eq_int i - root_eq_int j

theorem sum_roots : root 0 + root 1 + root 2 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (root_inj.ne (show (1 : Fin 3) ≠ 2 by decide)))
  linear_combination pair 0 1 (by decide) - pair 0 2 (by decide)

def delta : 𝓞 K :=
  (root 0 - root 1) * (root 1 - root 2) * (root 2 - root 0)

theorem disc : delta ^ 2 = -23 := by
  have h := pair 0 1 (by decide)
  have hc : root 2 = -root 0 - root 1 := by linear_combination sum_roots
  have ht : root 0 * root 1 * (root 0 + root 1) = -1 := by
    linear_combination root 0 * h - root_eq_int 0
  unfold delta
  rw [hc]
  have hw (a b : 𝓞 K) :
      ((a-b)*(b-(-a-b))*((-a-b)-a))^2 =
        4*(a^2+a*b+b^2)^3 - 27*(a*b*(a+b))^2 := by ring
  rw [hw, h, ht]
  norm_num

def reduced (Q : Ideal (𝓞 K)) (i : Fin 3) : (𝓞 K) ⧸ Q := Ideal.Quotient.mk Q (root i)

theorem reduced_eq (Q : Ideal (𝓞 K)) (i : Fin 3) :
    reduced Q i ^ 3 - reduced Q i - 1 = 0 := by
  simpa [reduced] using congrArg (Ideal.Quotient.mk Q) (root_eq_int i)

theorem reduced_inj {p : ℕ} [hp : Fact p.Prime] (hn : p ≠ 23)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [CharP ((𝓞 K) ⧸ Q) p] :
    Function.Injective (reduced Q) := by
  have hnz : (23 : (𝓞 K) ⧸ Q) ≠ 0 := by
    have nd : ¬ p ∣ 23 := fun h ↦ hn
      ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 23)).mp h)
    simpa using (mt (CharP.cast_eq_zero_iff ((𝓞 K) ⧸ Q) p 23).mp nd)
  have ne : Ideal.Quotient.mk Q delta ≠ 0 := by
    intro h
    have he := congrArg (Ideal.Quotient.mk Q) disc
    norm_num [h] at he
    exact hnz he
  simp only [delta, map_mul, map_sub, ne_eq, mul_eq_zero, sub_eq_zero,
    not_or] at ne
  obtain ⟨⟨h01,h12⟩,h20⟩ := ne
  intro i j hij
  unfold reduced at hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (h01 hij)
    | exact False.elim (h01 hij.symm)
    | exact False.elim (h12 hij)
    | exact False.elim (h12 hij.symm)
    | exact False.elim (h20 hij)
    | exact False.elim (h20 hij.symm)

end
end Level23.Artin
