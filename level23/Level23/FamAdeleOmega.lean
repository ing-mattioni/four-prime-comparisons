module
public import Level23.FamAdeleCharacter
public import Level23.AdelicOmega

/-! The idèle class character of the lift at arbitrary positive level. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Matrix.GeneralLinearGroup
open scoped Classical
namespace Level23.Adelic.LevelN
noncomputable section

variable {N : ℕ} [NeZero N] {f : Form N} {χ : DirichletCharacter ℂ N}
variable (hf : f ≠ 0) (hχ : HasCharacter f χ)

theorem central_square (hq : χ.IsQuadratic) (u : Aˣ) : central hf hχ u ^ 2 = 1 := by
  obtain ⟨r, hr, h⟩ := balance (finiteUnit u)
  let r' := Units.mk0 r hr.ne'
  let u' := principalUnit r' * u
  obtain ⟨γ,_,_,hd⟩ := correct_scalar N (finiteUnit u') h
  have he : central hf hχ u' = central hf hχ u := by
    unfold u'
    rw [map_mul,central_principal,one_mul]
  have hn := ((Group.isUnit u').map (central hf hχ)).ne_zero
  have ht := (realUnit u').ne_zero
  have ht' : ((realUnit u').val : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [← he]
  rw [central_explicit hf hχ u' h _ hd] at hn ⊢
  rw [mul_pow,div_pow, ← Complex.ofReal_pow,sq_abs,Complex.ofReal_pow,
    div_self (pow_ne_zero _ ht'),mul_one]
  rcases hq (γ 1 1) with hz|ho|hm
  · rw [hz,zero_mul] at hn
    contradiction
  · rw [ho,one_pow]
  · rw [hm,neg_one_sq]

def omega (hf : f ≠ 0) (hχ : HasCharacter f χ) : IdeleClassGroup ℤ ℚ →ₜ* ℂ where
  toMonoidHom := QuotientGroup.lift (IdeleGroup.principalSubgroup ℤ ℚ) (central hf hχ)
    (by rintro _ ⟨r,rfl⟩; exact central_principal hf hχ r)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (central_continuous hf hχ)

theorem omega_action (u : Aˣ) (x : G A) :
    lift f (x * scalar2 u) = omega hf hχ (QuotientGroup.mk u) * lift f x :=
  central_action hf hχ u x

theorem omega_square (hq : χ.IsQuadratic) (x : IdeleClassGroup ℤ ℚ) : omega hf hχ x ^ 2 = 1 :=
  QuotientGroup.induction_on x (central_square hf hχ hq)

theorem omega_unitary (hq : χ.IsQuadratic) (x : IdeleClassGroup ℤ ℚ) : ‖omega hf hχ x‖ = 1 := by
  rcases sq_eq_one_iff.mp (omega_square hf hχ hq x) with h|h <;> simp [h]

theorem arch_sign (u : Aˣ) (h : finiteUnit u = 1) :
    central hf hχ u = (|(realUnit u).val| : ℝ) / ((realUnit u).val : ℂ) := by
  rw [central_explicit hf hχ u (by simp [h]) 1 (by simpa [h] using deep_zero N),Int.cast_one,
    map_one,one_mul]

theorem omega_infinite (r : infinity.Completionˣ) :
    omega hf hχ (IdeleClassGroup.ofCompletion ℤ ℚ infinity r) =
    ((|(realUnit (IdeleGroup.ofCompletion ℤ ℚ infinity r)).val| : ℝ) /
      ((realUnit (IdeleGroup.ofCompletion ℤ ℚ infinity r)).val : ℂ)) :=
  arch_sign hf hχ _ (Units.ext rfl)

theorem omega_minus_one : omega hf hχ (IdeleClassGroup.ofCompletion ℤ ℚ infinity (-1)) = -1 := by
  rw [omega_infinite,← Adelic.omega_infinite]
  exact Adelic.omega_minus_one

theorem omega_order (hq : χ.IsQuadratic) : orderOf (omega hf hχ) = 2 := by
  have H : omega hf hχ ^ 2 = 1 := by
    ext x
    exact omega_square hf hχ hq x
  have hn : omega hf hχ ≠ 1 := by
    intro he
    have H' := omega_minus_one hf hχ
    rw [he] at H'
    change (1:ℂ) = -1 at H'
    norm_num at H'
  exact orderOf_eq_prime H hn

end
end Level23.Adelic.LevelN
