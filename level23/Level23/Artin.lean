module
public import Level23.ArtinPlaces
public import Level23.AllPositive

@[expose] public section

/-! The Frobenius determinant and the eta coefficients at every finite place. -/

open NumberField Polynomial OMA.P_mo_398280_R1_H4
open scoped Classical
namespace Level23.Artin
noncomputable section

theorem trace_det {p : ℕ} [Fact p.Prime] (hn : p ≠ 23) (Q : Ideal (𝓞 K))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : G} (hg : IsArithFrobAt ℤ g Q) :
    (std (perm g)).trace = e p ∧ (std (perm g)).det = chi23Val p := by
  rw [std_trace, std_det, frob_fixed hn Q hg, all_primes, character_iff hn]
  by_cases hs : IsSquare (-23 : ZMod p)
  · rcases split_rootCount hn hs with hr | hr <;> norm_num [hs, hr]
  · simp [hs, (inert_prime hs).1]

theorem good_factor {p : ℕ} [Fact p.Prime] (hn : p ≠ 23) (Q : Ideal (𝓞 K))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : G} (hg : IsArithFrobAt ℤ g Q) :
    LocalFactor Q g 2 (etaEuler p) := by
  refine ⟨LinearMap.id, (std (perm g)).map (Int.castRingHom ℂ),
    Function.injective_id, fun v ↦ ⟨fun _ ↦ ⟨v,rfl⟩, ?_⟩, fun _ ↦ rfl, ?_⟩
  · intro _ t ht
    rw [unramified hn Q ht, map_one]
    rfl
  · obtain ⟨ht,hd⟩ := trace_det hn Q hg
    rw [matrix_factor, ht, hd, etaEuler]

theorem bad_factor (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(23 : ℤ)})] {g : G} (hg : IsArithFrobAt ℤ g Q) :
    LocalFactor Q g 1 (etaEuler 23) := by
  obtain ⟨w,hw,hv,hg'⟩ := ramified_line Q hg
  let B : (Fin 1 → ℂ) →ₗ[ℂ] V :=
    { toFun := fun x ↦ x 0 • w
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [smul_smul] }
  have hb (x : Fin 1 → ℂ) : Fixed Q (B x) := (hv _).mpr ⟨x 0,rfl⟩
  refine ⟨B,1,?_,fun v ↦ ⟨?_,?_⟩,?_,?_⟩
  · intro x y he
    have hh : x 0 = y 0 := smul_left_injective ℂ hw he
    funext j
    fin_cases j
    exact hh
  · intro h
    obtain ⟨c,hc⟩ := (hv v).mp h
    exact ⟨fun _ ↦ c, hc.symm⟩
  · rintro ⟨x,rfl⟩
    exact hb x
  · intro x
    rw [Matrix.one_mulVec]
    exact hg' _ (hb x)
  · rw [euler_eq]
    simp [cubicEuler, Matrix.charpolyRev]

/-- Comparison at every finite prime, independent of all local choices. -/
theorem local_factor (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 K))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : G} (hg : IsArithFrobAt ℤ g Q) :
    LocalFactor Q g (if p = 23 then 1 else 2) (etaEuler p) := by
  by_cases hn : p = 23
  · subst p
    rw [ite_eq_left rfl]
    exact bad_factor Q hg
  rw [ite_eq_right hn]
  exact good_factor hn Q hg

/-- At each prime there exist a place and an arithmetic Frobenius lift.
The local Artin determinant in inertia-invariant coordinates is the
denominator of the actual eta prime-power series. -/
theorem correspondence (p : ℕ) [Fact p.Prime] :
    ∃ Q : Ideal (𝓞 K), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ∃ g : G, IsArithFrobAt ℤ g Q ∧
        LocalFactor Q g (if p = 23 then 1 else 2) (etaEuler p) ∧
        PowerSeries.mk (fun k : ℕ ↦ e (p^k)) * (etaEuler p : PowerSeries ℤ) = 1 := by
  obtain ⟨Q,hQ,hp,g,hg⟩ := exists_prime_frob (K := K) p
  exact ⟨Q,hQ,hp,g,hg,local_factor p Q hg,by rw [euler_eq]; exact local_series p⟩

end
end Level23.Artin
