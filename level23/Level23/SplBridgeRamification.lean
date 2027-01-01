module
public import Level23.ArtinConductor

/-! Termination of the lower ramification filtration over an arbitrary
number field by Krull intersection and finiteness of the Galois group. -/
@[expose] public section
open NumberField Filter Level23.Artin
open scoped Classical Pointwise nonZeroDivisors
namespace Level23.LineB.Local
noncomputable section

variable {L : Type*} [Field L] [NumberField L] (Q : Ideal (𝓞 L))

theorem separated (hq : Q ≠ ⊤) (g : Gal(L/ℚ))
    (h : ∀ i, g ∈ lowerRamification Q i) : g = 1 := by
  have he (x : 𝓞 L) : g • x = x := by
    apply sub_eq_zero.mp
    change g • x - x ∈ (⊥ : Ideal (𝓞 L))
    rw [← Ideal.iInf_pow_eq_bot_of_isDomain Q hq]
    rw [Submodule.mem_iInf]
    intro j
    exact Ideal.pow_le_pow_right (Nat.le_succ j) (Ideal.mem_inertia.mp (h j) x)
  have he' : g.toRingHom = RingHom.id L := by
    apply IsLocalization.ringHom_ext (𝓞 L)⁰
    ext x
    exact congrArg (algebraMap (𝓞 L) L) (he x)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun he' x

theorem termination (hq : Q ≠ ⊤) :
    ∃ n : ℕ, ∀ i ≥ n, lowerRamification Q i = ⊥ := by
  have ha : ∀ᶠ i in atTop, ∀ g : Gal(L/ℚ), g ∈ lowerRamification Q i → g = 1 := by
    apply eventually_all.mpr
    intro g
    by_cases hg : g = 1
    · exact Eventually.of_forall fun _ _ => hg
    obtain ⟨j,hj⟩ := not_forall.mp (mt (separated Q hq g) hg)
    filter_upwards [eventually_ge_atTop j] with i hi h
    exact (hj (lowerRamification_antitone Q hi h)).elim
  exact eventually_atTop.mp (ha.mono fun _ h => bot_unique fun g hg =>
    Subgroup.mem_bot.mpr (h g hg))

theorem frobenius_normalizes [Q.IsPrime] {g : Gal(L/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    g ∈ Subgroup.normalizer (Q.inertia Gal(L/ℚ)) := by
  have he : g • Q = Q := MulAction.mem_stabilizer_iff.mp hg.mem_stabilizer
  rw [Subgroup.mem_normalizer_iff_map_conj_eq,← Ideal.inertia_smul,he]

theorem frobenius_coset [Q.IsPrime] {g h : Gal(L/ℚ)} (hg : IsArithFrobAt ℤ g Q)
    (hh : IsArithFrobAt ℤ h Q) : g⁻¹ * h ∈ Q.inertia Gal(L/ℚ) := by
  have he := (Subgroup.mem_normalizer_iff''.mp (frobenius_normalizes Q hg) _).mp
    (IsArithFrobAt.mul_inv_mem_inertia hh hg)
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using he

end
end Level23.LineB.Local
