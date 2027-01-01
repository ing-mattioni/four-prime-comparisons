module
public import Level23.Newform

/-!
Degeneracy maps in weight one. Conjugation by diag(d,1) brings every
element of Γ₀(N) into Γ₀(M) if Md divides N. The downstairs character
therefore acts upstairs through its imprimitive lift.
-/
@[expose] public section
open UpperHalfPlane CongruenceSubgroup DirichletCharacter OMA.Mo131814
open scoped MatrixGroups
namespace Level23.Artin.CubicFamily
noncomputable section

theorem old_transforms {N : ℕ} [NeZero N] {f : ℍ → ℂ} (h : Level23.Classical.Old N f) :
    ∃ χ : DirichletCharacter ℂ N, ¬ χ.IsPrimitive ∧ ∀ γ ∈ Gamma0 N, ∀ z : ℍ,
      f (γ • z) = χ (γ 1 1) * (γ 1 0 * (z : ℂ) + γ 1 1) * f z := by
  obtain ⟨M,d,ψ,g,hlt,hd,hg,rfl⟩ := h
  have hM : M ∣ N := dvd_trans (dvd_mul_right _ d) hd
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos ((dvd_mul_left d M).trans hd) (NeZero.pos N)
  refine ⟨changeLevel hM ψ,?_,?_⟩
  · rw [isPrimitive_def,conductor_changeLevel]
    exact ne_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hM (NeZero.pos N))
      ψ.conductor_dvd_level) hlt)
  intro γ hγ z
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.property
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hc : IsCoprime (γ 1 1) N := by
    refine ⟨γ 0 0,-γ 0 1*t,?_⟩
    rw [ht] at hdet
    linear_combination hdet
  have hdiv : ((M:ℤ)*d) ∣ (N:ℤ) := by exact_mod_cast hd
  obtain ⟨u,hu⟩ := hdiv
  let k := (M:ℤ)*u*t
  have hk : γ 1 0 = (d:ℤ)*k := by rw [ht,hu]; dsimp [k]; ring
  have hdet' : γ 0 0 * γ 1 1 - (d*γ 0 1) * k = 1 := by
    rw [hk] at hdet
    linear_combination hdet
  let δ := mkSL (γ 0 0) (d*γ 0 1) k (γ 1 1) hdet'
  have hδ : δ ∈ Gamma0 M := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨u*t,mul_assoc _ _ _⟩
  have hz (w : ℍ) : (ofComplex (d * w) : ℂ) = d * (w : ℂ) := by
    have him : 0 < (d * (w : ℂ)).im := by
      simpa using mul_pos (show 0 < (d:ℝ) by exact_mod_cast hdp) w.im_pos
    rw [ofComplex_apply_of_im_pos him]
  have hz' : ofComplex (d * (↑(γ • z) : ℂ)) = δ • ofComplex (d * z) := by
    apply UpperHalfPlane.ext
    rw [hz,coe_specialLinearGroup_apply,coe_specialLinearGroup_apply,hz,hk]
    simp [δ,mkSL]
    rw [← mul_div_assoc]
    congr 1 <;> ring
  dsimp only
  rw [hz',hg.2 δ hδ,changeLevel_eq_cast_of_dvd' ψ hM hc,hz,hk]
  change ψ (γ 1 1) * ((k:ℂ) * (d*z) + γ 1 1) * _ = _
  push_cast
  ring

end
end Level23.Artin.CubicFamily
