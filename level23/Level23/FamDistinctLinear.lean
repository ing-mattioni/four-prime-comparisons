module
public import Level23.FamDistinct

/-!
For any finite subset take a common level. The lifted nebentypus characters
have distinct conductors. Slashing a putative dependence by matrices realizing
every invertible residue reduces the claim to Dedekind independence.
-/
@[expose] public section
open UpperHalfPlane CongruenceSubgroup DirichletCharacter
open scoped MatrixGroups ModularForm Classical
namespace Level23.Artin.CubicFamily
noncomputable section

theorem gamma0_lift_unit {N : ℕ} [NeZero N] (x : ZMod N) (hx : IsUnit x) :
    ∃ γ : SL(2,ℤ), γ ∈ Gamma0 N ∧ (γ 1 1 : ZMod N) = x := by
  have h : x.val.Coprime N := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hx)
  have hc : IsCoprime (x.val : ℤ) N := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa only [Int.gcd,Int.natAbs_natCast] using h
  obtain ⟨a,k,hak⟩ := hc
  refine ⟨OMA.Mo131814.mkSL a (-k) N x.val (by linear_combination hak),?_,?_⟩
  · apply Gamma0_mem.mpr
    change ((N : ℤ) : ZMod N) = 0
    simp
  · change ((x.val : ℤ) : ZMod N) = x
    simp

variable {ι : Type*}

theorem finite_forms_linearIndependent [Fintype ι] (f : ι → Parameter) (hs : ∀ i, System (f i))
    (hin : Function.Injective (fun i => level (f i))) :
    LinearIndependent ℂ (fun i => formFun (f i)) := by
  let M := ∏ i, level (f i)
  have hM : 0 < M := Finset.prod_pos fun i _ => level_pos (f i)
  let _ : NeZero M := ⟨hM.ne'⟩
  have hd (i : ι) : (disc (f i)).natAbs ∣ M := Finset.dvd_prod_of_mem (fun j => level (f j)) (Finset.mem_univ i)
  let χ (i : ι) : DirichletCharacter ℂ M := changeLevel (hd i) (nebentypus (disc (f i)))
  have hcond (i : ι) : (χ i).conductor = level (f i) := by
    dsimp only [χ]
    rw [conductor_changeLevel]
    exact (hs i).arithmetic.quadratic.1
  have hinj : Function.Injective (fun i => (χ i).toMonoidHom) := by
    intro i j he
    have hc : χ i = χ j := by
      apply DFunLike.ext
      intro x
      exact DFunLike.congr_fun he x
    apply hin
    change level (f i) = level (f j)
    rw [← hcond,← hcond,hc]
  have hlin : LinearIndependent ℂ (fun i => ⇑(χ i)) :=
    (linearIndependent_monoidHom (ZMod M) ℂ).comp _ hinj
  apply Fintype.linearIndependent_iff.mpr
  intro b hb
  have hsum (z : ℍ) : ∑ i, (b i * formFun (f i) z) • ⇑(χ i) = 0 := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    by_cases hu : IsUnit x
    · let a : ℤ := x.val
      have ha : (a : ZMod M) = x := by simp [a]
      have hcop : IsCoprime a M := by
        have h : x.val.Coprime M := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hu)
        rw [Int.isCoprime_iff_gcd_eq_one]
        simpa only [a,Int.gcd,Int.natAbs_natCast] using h
      obtain ⟨d,k,hdk⟩ := hcop
      let γ := OMA.Mo131814.mkSL a (-k) M d (by linear_combination hdk)
      have hg (i : ι) : γ ∈ Gamma0 (level (f i)) := by
        apply Gamma0_mem.mpr
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        change (level (f i) : ℤ) ∣ (M : ℤ)
        exact_mod_cast (show level (f i) ∣ M from hd i)
      have he (i : ι) : (formFun (f i) ∣[(1:ℤ)] γ) z = χ i x * formFun (f i) z := by
        dsimp only [χ]
        rw [(hs i).transformation γ (hg i), ← ha,
          changeLevel_eq_cast_of_dvd' _ _ (show IsCoprime a M from ⟨d,k,hdk⟩),
          nebentypus_int (show disc (f i) < 0 from Lattice.discr_negative _)]
        rfl
      calc
        _ = ∑ i, b i * (formFun (f i) ∣[(1:ℤ)] γ) z := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [he]; ring
        _ = 0 := by
            have hh := congrFun hb (γ • z)
            simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
            simp only [ModularForm.SL_slash_apply,← mul_assoc,← Finset.sum_mul,hh,zero_mul]
    · simp [MulChar.map_nonunit _ hu]
  intro i
  obtain ⟨z,hz⟩ := Function.ne_iff.mp (theta_nonzero (f i) (disc (f i)))
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin _ (hsum z) i)).resolve_right hz

/-- Distinct normalized levels give independent holomorphic functions, even
on an infinite indexing set. -/
theorem forms_linearIndependent (f : ι → Parameter) (hs : ∀ i, System (f i))
    (hin : Function.Injective (fun i => level (f i))) :
    LinearIndependent ℂ (fun i => formFun (f i)) := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  exact finite_forms_linearIndependent (fun i : s => f i) (fun i => hs i)
    (hin.comp Subtype.val_injective)

end
end Level23.Artin.CubicFamily
