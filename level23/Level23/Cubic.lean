module
/-
Adapted from Left to Solve, copyright 2026 Guillaume Baud and contributors.
Apache-2.0. See ../NOTICE and ../LICENSE.
Source https://github.com/lefttosolve2/open-math-agents/tree/a74eded11052131fba9681aeb9f07fbc0541e908
statements/mo-317088.lean and proofs/mo-317088.lean
Statement by @Kay0k1. Proof by @xor2k.
Changes by OpenAI Codex for ing-mattioni: inline definitions, expose
supporting results, omit unrelated statements and adapt imports.
-/
public import Mathlib

@[expose] public section

namespace OMA.S_mo_317088

/- The class group representation of an imaginary quadratic field in an explicit case.
The field Q(sqrt(-23)) has class number 3 and its Hilbert class field is the splitting field
of X^3 - X - 1 (classical facts, not formalised here). The statement concerns the Galois group
of that cubic over Q, acting on its three complex roots.
(1) The action on the roots is a bijection onto all permutations, so the group is S_3.
(2) For any ordering a, b, c of the complex roots, ((a-b)(b-c)(c-a))^2 = -23: the quadratic
    subfield is Q(sqrt(-23)) and the sign character `chi` is its quadratic character.
(3) There is a faithful representation rho into 2x2 matrices over F_3 which is upper
    triangular with diagonal characters (chi, 1), whose image is the whole group of such
    matrices, which has no invariant line complementary to the fixed one (the extension is
    not split), and whose trace is congruent modulo 3 to the character
    (number of fixed roots) - 1 of the irreducible two dimensional Artin representation
    of S_3, the one attached to the weight one cusp form of level 23. -/

open Polynomial

/-- The cubic of discriminant -23. -/
noncomputable def cubic : ℚ[X] := X ^ 3 - X - 1

instance : Fact ((cubic.map (algebraMap ℚ ℂ)).Splits) := Polynomial.Gal.splits_ℚ_ℂ

/-- The action of the Galois group of the cubic on its three complex roots. -/
noncomputable def act : cubic.Gal →* Equiv.Perm (cubic.rootSet ℂ) :=
  Polynomial.Gal.galActionHom cubic ℂ

/-- The sign character of the Galois group, with values in F_3. -/
noncomputable def chi (σ : cubic.Gal) : ZMod 3 :=
  ((Equiv.Perm.sign (act σ) : ℤˣ) : ℤ)

/-- The upper triangular matrix with diagonal (e, 1) and upper right entry b. -/
def tri (e b : ZMod 3) : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![e, b; 0, 1]

end OMA.S_mo_317088

open Polynomial OMA.S_mo_317088

namespace OMA_Helpers

def f : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) (ZMod 3) where
  toFun s := tri ((s 1 : ZMod 3) - (s 0 : ZMod 3)) (s 0 : ZMod 3)
  map_one' := by decide
  map_mul' := by decide +kernel

lemma f_inj : ∀ s t, f s = f t → s = t := by decide +kernel

lemma f_tri : ∀ s : Equiv.Perm (Fin 3),
    f s = tri (((Equiv.Perm.sign s : ℤˣ) : ℤ) : ZMod 3) (f s 0 1) := by decide +kernel

lemma f_surj : ∀ e b : ZMod 3, e = 1 ∨ e = -1 → ∃ s, f s = tri e b := by decide +kernel

lemma f_trace : ∀ s : Equiv.Perm (Fin 3), Matrix.trace (f s) =
    ((Finset.univ.filter (fun x => s x = x)).card : ZMod 3) - 1 := by decide +kernel

lemma f_line : ∀ w : Fin 2 → ZMod 3, w 1 ≠ 0 →
    ¬ ∃ c : ZMod 3, (tri 1 1).mulVec w = c • w := by decide +kernel

lemma fix {α : Type*} (e : α ≃ Fin 3) (s : Equiv.Perm α) :
    (Function.fixedPoints ⇑s).ncard =
      (Finset.univ.filter (fun x => e.permCongr s x = x)).card := by
  rw [← Set.ncard_image_of_injective _ e.injective, ← Set.ncard_coe_finset]
  congr 1
  ext x
  rw [Finset.mem_coe, Finset.mem_filter, Equiv.permCongr_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : s y = y := hy
    simp [hy']
  · rintro ⟨-, h⟩
    refine ⟨e.symm x, ?_, by simp⟩
    change s (e.symm x) = e.symm x
    rw [← e.apply_eq_iff_eq, h, Equiv.apply_symm_apply]

lemma irr : Irreducible cubic := X_pow_sub_X_sub_one_irreducible_rat (n := 3) (by norm_num)

lemma deg : cubic.natDegree = 3 := by
  unfold cubic
  compute_degree!

lemma card3 : Fintype.card (cubic.rootSet ℂ) = 3 := by
  rw [card_rootSet_eq_natDegree irr.separable (IsAlgClosed.splits _), deg]

lemma real_unique (x y : ℝ) (hx : x ^ 3 - x - 1 = 0) (hy : y ^ 3 - y - 1 = 0) : x = y := by
  by_contra hne
  have h : x ^ 2 + x * y + y ^ 2 = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hne)
    linear_combination hx - hy
  have h4 : 0 ≤ 4 / 3 - x ^ 2 := by nlinarith [sq_nonneg (x + 2 * y)]
  have h5 := mul_nonneg h4 (sq_nonneg (x ^ 2 - 1 / 3))
  have h6 : x ^ 2 * (x ^ 2 - 1) ^ 2 = 1 := by
    linear_combination (x ^ 3 - x + 1) * hx
  nlinarith

lemma real_card : Fintype.card (cubic.rootSet ℝ) ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have hx' := (mem_rootSet.1 hx).2
  have hy' := (mem_rootSet.1 hy).2
  simp [cubic] at hx' hy'
  exact Subtype.ext (real_unique x y hx' hy')

lemma bij : Function.Bijective act := by
  have h3 := card3
  have h1 := real_card
  apply Gal.galActionHom_bijective_of_prime_degree' irr
  · rw [deg]; norm_num
  · convert (show Fintype.card (cubic.rootSet ℝ) + 1 ≤ Fintype.card (cubic.rootSet ℂ) by omega)
  · convert (show Fintype.card (cubic.rootSet ℂ) ≤ Fintype.card (cubic.rootSet ℝ) + 3 by omega)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.S_mo_317088.cubic_result :
    Function.Bijective act ∧
    (∀ a b c : ℂ, cubic.map (algebraMap ℚ ℂ) = (X - C a) * (X - C b) * (X - C c) →
      ((a - b) * (b - c) * (c - a)) ^ 2 = -23) ∧
    ∃ ρ : cubic.Gal →* Matrix (Fin 2) (Fin 2) (ZMod 3),
      Function.Injective ρ ∧
      (∀ σ, ∃ b : ZMod 3, ρ σ = tri (chi σ) b) ∧
      (∀ e b : ZMod 3, e = 1 ∨ e = -1 → ∃ σ, ρ σ = tri e b) ∧
      (¬ ∃ w : Fin 2 → ZMod 3, w 1 ≠ 0 ∧ ∀ σ, ∃ c : ZMod 3, (ρ σ).mulVec w = c • w) ∧
      (∀ σ, Matrix.trace (ρ σ) =
        ((Function.fixedPoints ⇑(act σ)).ncard : ZMod 3) - 1) := by
  refine ⟨bij, ?_, ?_⟩
  · intro a b c h
    have h0 := congrArg (eval 0) h
    have h1 := congrArg (eval 1) h
    have h2 := congrArg (eval (-1)) h
    simp [cubic] at h0 h1 h2
    have e3 : a * b * c = 1 := by linear_combination -h0
    have e1 : a + b + c = 0 := by linear_combination (1/2) * h1 + (1/2) * h2 + h0
    have e2 : a * b + b * c + c * a = -1 := by
      linear_combination (-1/2) * h1 + (1/2) * h2
    obtain rfl : c = -a - b := by linear_combination e1
    have e2' : a ^ 2 + a * b + b ^ 2 = 1 := by linear_combination -e2
    have e3' : a * b * (a + b) = -1 := by linear_combination -e3
    have : ((a - b) * (b - (-a - b)) * ((-a - b) - a)) ^ 2
        = 4 * (a ^ 2 + a * b + b ^ 2) ^ 3 - 27 * (a * b * (a + b)) ^ 2 := by ring
    rw [this, e2', e3']
    norm_num
  · let e : cubic.rootSet ℂ ≃ Fin 3 := Fintype.equivFinOfCardEq card3
    let ρ : cubic.Gal →* Matrix (Fin 2) (Fin 2) (ZMod 3) :=
      f.comp (e.permCongrHom.toMonoidHom.comp act)
    have hρ : ∀ σ, ρ σ = f (e.permCongr (act σ)) := fun σ => rfl
    have hs : ∀ a b : ZMod 3, a = 1 ∨ a = -1 → ∃ σ, ρ σ = tri a b := by
      intro a b hab
      obtain ⟨s, hs⟩ := f_surj a b hab
      obtain ⟨σ, hσ⟩ := bij.2 (e.permCongr.symm s)
      exact ⟨σ, by rw [hρ, hσ, Equiv.apply_symm_apply, hs]⟩
    refine ⟨ρ, ?_, ?_, hs, ?_, ?_⟩
    · intro σ τ h
      exact bij.1 (e.permCongr.injective (f_inj _ _ h))
    · intro σ
      refine ⟨f (e.permCongr (act σ)) 0 1, (f_tri (e.permCongr (act σ))).trans ?_⟩
      rw [Equiv.Perm.sign_permCongr]
      unfold chi
      congr!
    · rintro ⟨w, hw, h⟩
      obtain ⟨σ, hσ⟩ := hs 1 1 (Or.inl rfl)
      have := h σ
      rw [hσ] at this
      exact f_line w hw this
    · intro σ
      rw [hρ, f_trace, fix e]
