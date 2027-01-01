module
public import Level23.Class23Ideals
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
The class group of the discriminant field and its two faithful cubic characters.
An isomorphism chosen by cardinality has two orientations. A statement that
distinguishes the actual image of a prime from its inverse needs reciprocity.
-/
@[expose] public section
open NumberField Ideal
open scoped nonZeroDivisors
namespace Level23.Artin.CubicInduction
noncomputable section

def P : (Ideal (𝓞 D))⁰ :=
  ⟨shortIdeal 2 w, absNorm_pos_iff_mem_nonZeroDivisors.mp
    (by rw [(norm_short 2 (.inl rfl)).1]; decide)⟩

def Pbar : (Ideal (𝓞 D))⁰ :=
  ⟨shortIdeal 2 (1-w), absNorm_pos_iff_mem_nonZeroDivisors.mp
    (by rw [(norm_short 2 (.inl rfl)).2]; decide)⟩

theorem norm_P : absNorm P.val = 2 := (norm_short 2 (.inl rfl)).1
theorem norm_Pbar : absNorm Pbar.val = 2 := (norm_short 2 (.inl rfl)).2

theorem P_Pbar : P.val * Pbar.val = Ideal.span {(2 : 𝓞 D)} := by
  simpa [P, Pbar] using prod_short 2 (.inl rfl)

theorem P_ne_Pbar : P.val ≠ Pbar.val := by
  intro h
  have hw : w ∈ P.val := Ideal.subset_span (by simp)
  have hc : 1 - w ∈ Pbar.val := Ideal.subset_span (by simp)
  rw [← h] at hc
  have ht := (Ideal.eq_top_iff_one P.val).mpr (show (1 : 𝓞 D) ∈ P.val by
    simpa using P.val.add_mem hc hw)
  have := norm_P
  rw [ht, absNorm_top] at this
  contradiction

theorem small_norm_scalar (x : 𝓞 D) (hx : (Algebra.norm ℤ x).natAbs ≤ 4) :
    ∃ a : ℤ, x = a ∧ Algebra.norm ℤ x = a^2 := by
  obtain ⟨a,b,rfl⟩ := coords x
  rw [norm_formula] at hx ⊢
  have hb : b = 0 := by
    by_contra hb
    have hh : a^2 + a*b + 6*b^2 ≤ 4 := by omega
    have hb' : (1 : ℤ) ≤ b^2 := by
      have := sq_pos_of_ne_zero hb
      omega
    nlinarith [sq_nonneg (2*a+b)]
  exact ⟨a, by simp [hb]⟩

theorem P_class_ne_one : ClassGroup.mk0 P ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := (Submodule.isPrincipal_iff _).mp ((ClassGroup.mk0_eq_one_iff P.property).mp h)
  change P.val = Ideal.span {x} at hx
  have hn := norm_P
  rw [hx, absNorm_span_singleton] at hn
  obtain ⟨a, -, ha⟩ := small_norm_scalar x (by omega)
  rw [ha] at hn
  have : a^2 = 2 := by have := sq_nonneg a; omega
  have h' : a ≤ -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a ≥ 2 := by omega
  rcases h' with h|rfl|rfl|rfl|h <;> nlinarith

theorem P_class_ne_inv : ClassGroup.mk0 P ≠ (ClassGroup.mk0 P)⁻¹ := by
  intro h
  obtain ⟨x, -, hx⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp h
  have hn := congrArg Ideal.absNorm hx
  rw [map_mul, norm_P, absNorm_span_singleton] at hn
  obtain ⟨a, rfl, ha⟩ := small_norm_scalar x (by omega)
  rw [ha] at hn
  have ha2 : a^2 = (2:ℤ)^2 := by have := sq_nonneg a; omega
  apply P_ne_Pbar
  apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero P)
  rw [hx, P_Pbar]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha2 with rfl|rfl <;> simp

theorem Pbar_class : ClassGroup.mk0 Pbar = (ClassGroup.mk0 P)⁻¹ :=
  ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨2, by norm_num, (mul_comm _ _).trans P_Pbar⟩

theorem class_cases (C : ClassGroup (𝓞 D)) :
    C = 1 ∨ C = ClassGroup.mk0 P ∨ C = (ClassGroup.mk0 P)⁻¹ := by
  obtain ⟨I, rfl, hI⟩ := small_rep C
  have hp := absNorm_pos_of_nonZeroDivisors I
  rcases (show absNorm I.val = 1 ∨ absNorm I.val = 2 ∨ absNorm I.val = 3 by omega) with h|h|h
  · have : I = 1 := Subtype.ext ((absNorm_eq_one_iff.mp h).trans Ideal.one_eq_top.symm)
    exact .inl (by rw [this, map_one])
  · rcases small_classify (.inl rfl) h with hi|hi
    · exact .inr (.inl (congrArg ClassGroup.mk0 (Subtype.ext hi : I = P)))
    · exact .inr (.inr ((congrArg ClassGroup.mk0 (Subtype.ext hi : I = Pbar)).trans Pbar_class))
  · rcases small_classify (.inr rfl) h with hi|hi
    · right; right
      apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
      refine ⟨w, fun he ↦ ?_, ?_⟩
      · have hw := norm_w
        rw [he, Algebra.norm_zero] at hw
        contradiction
      · rw [mul_comm, hi]
        exact prod_23_short (u := w) (by linear_combination -w_eq)
    · right; left
      rw [← inv_inv (ClassGroup.mk0 P), ← Pbar_class]
      apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
      refine ⟨1-w, fun he ↦ ?_, ?_⟩
      · have hw := norm_wbar
        rw [he, Algebra.norm_zero] at hw
        contradiction
      · rw [mul_comm, hi]
        exact prod_23_short (u := 1-w) (by linear_combination -w_eq)

theorem class_number : NumberField.classNumber D = 3 := by
  let f : Fin 3 → ClassGroup (𝓞 D) := ![1, ClassGroup.mk0 P, (ClassGroup.mk0 P)⁻¹]
  have hf : Function.Injective f := by
    intro i j
    have h := P_class_ne_one
    have h' := P_class_ne_inv
    have h'' : (ClassGroup.mk0 P)⁻¹ ≠ 1 := inv_ne_one.mpr h
    fin_cases i <;> fin_cases j <;> simp [f, h, h', h'', Ne.symm h, Ne.symm h', Ne.symm h'']
  have hs : Function.Surjective f := by
    intro C
    rcases class_cases C with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)).symm.trans (Fintype.card_fin _)


theorem class_card : Nat.card (ClassGroup (𝓞 D)) = 3 :=
  Nat.card_eq_fintype_card.trans class_number

/-- Abstract identification, with the choice of orientation left open. -/
def classEquiv : ClassGroup (𝓞 D) ≃* H := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact mulEquivOfPrimeCardEq class_card card_H

theorem chi_faithful : Function.Injective chi := by
  have he : ∀ h : H, chi h = 1 → h = 1 := by
    intro h hh
    rcases three h.val h.property with hx|hx|hx
    · exact Subtype.ext hx
    · have h' : h = ⟨a,a_mem⟩ := Subtype.ext hx
      rw [h',chi_a] at hh
      exact (z_primitive.ne_one (by decide) hh).elim
    · have h' : h = (⟨a,a_mem⟩ : H) * ⟨a,a_mem⟩ := Subtype.ext hx
      rw [h', map_mul, chi_a, ← sq] at hh
      have hm := z_primitive.pow_eq_one
      rw [pow_succ, hh, one_mul] at hm
      exact (z_primitive.ne_one (by decide) hm).elim
  intro x y heq
  apply mul_inv_eq_one.mp
  apply he
  rw [map_mul, heq, ← map_mul, mul_inv_cancel, map_one]

def classChi : ClassGroup (𝓞 D) →* ℂ := chi.comp classEquiv.toMonoidHom

theorem classChi_injective : Function.Injective classChi :=
  chi_faithful.comp classEquiv.injective

theorem classChi_order : orderOf classChi = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime
  · ext c
    rw [MonoidHom.pow_apply, ← map_pow, ← class_card, pow_card_eq_one', map_one]
    rfl
  · intro h
    apply P_class_ne_one
    apply classChi_injective
    rw [h]; rfl

theorem class_character :
    ∃ ψ : ClassGroup (𝓞 D) →* ℂ, orderOf ψ = 3 ∧ Function.Injective ψ :=
  ⟨classChi, classChi_order, classChi_injective⟩

end
end Level23.Artin.CubicInduction
