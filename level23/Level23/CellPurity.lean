module
public import Level23.CellUnified

/-! Purity of each weight space is a consequence of the Galois action.
At every p ≠ ℓ, an eigenvalue is p^j times a root of unity. This holds
even on a subspace and for every conjugate under field embeddings. -/
@[expose] public section
open NumberField Module
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split ArtinExtension LineB LineB.Tate

local notation "Qbar" => AlgebraicClosure ℚ
variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {ρ : Representation k Absolute V} {ℓ r : ℕ} [Fact ℓ.Prime] {i : ℤ_[ℓ] →+* k}
    {W : Subrepresentation (graded ρ ℓ r i)} {j : Fin (r+1)}

omit [CharZero k] in
theorem supported_pow (hw : Supported W j) {p : ℕ} [Fact p.Prime] (hne : p ≠ ℓ)
    (Q : Ideal (𝓞 Qbar)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Absolute} (hg : IsArithFrobAt ℤ g Q) {n : ℕ} (hn : ρ (g^n) = 1)
    (x : W.toSubmodule) : (W.toRepresentation g ^ n) x = ((p : k)^j.val)^n • x := by
  rw [← map_pow]
  apply Subtype.ext
  funext b
  change power ℓ b.val i (g^n) • ρ (g^n) (x.val b) = ((p : k)^j.val)^n • x.val b
  rw [hn,Module.End.one_apply,map_pow,power_frob ℓ _ i Q hne hg]
  by_cases hb : b = j
  · rw [hb]
  rw [hw x b hb,smul_zero,smul_zero]

omit [CharZero k] in
theorem pure_eigenvalue (hw : Supported W j) {p : ℕ} [Fact p.Prime] (hne : p ≠ ℓ)
    (Q : Ideal (𝓞 Qbar)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Absolute} (hg : IsArithFrobAt ℤ g Q) {n : ℕ} (hn : ρ (g^n) = 1)
    {α : k} (hα : Module.End.HasEigenvalue (W.toRepresentation g) α) :
    α^n = ((p : k)^j.val)^n := by
  obtain ⟨x,hx⟩ := hα.exists_hasEigenvector
  exact smul_left_injective k hx.2 ((hx.pow_apply n).symm.trans (supported_pow hw hne Q hg hn x))

omit [CharZero k] in
theorem pure_norm (hw : Supported W j) (hf : (Set.range ρ).Finite)
    {p : ℕ} [Fact p.Prime] (hne : p ≠ ℓ)
    (Q : Ideal (𝓞 Qbar)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Absolute} (hg : IsArithFrobAt ℤ g Q)
    {α : k} (hα : Module.End.HasEigenvalue (W.toRepresentation g) α) (σ : k →+* ℂ) :
    ‖σ α‖ = (p : ℝ)^j.val := by
  obtain ⟨n,hn,he⟩ := finite_exponent ρ hf
  have hh := congrArg (fun z => ‖σ z‖) (pure_eigenvalue hw hne Q hg (he g) hα)
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) hn.ne').mp
  simpa only [map_pow,map_natCast,norm_pow,Complex.norm_natCast] using hh

theorem finite_split (m : Parameter) (K : Type) [Field K] : (Set.range (H m K)).Finite := by
  obtain ⟨R,hr,_⟩ := quotient_action _ (h0_kernel m K)
  refine (Set.finite_range R).subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨Geom.restrict m g,(DFunLike.congr_fun hr g).symm⟩

variable {m : Parameter}

theorem projective_purity (U : Subrepresentation (projectiveModel m ℓ r)) (hu : Supported U j)
    {p : ℕ} [Fact p.Prime] (hne : p ≠ ℓ)
    (Q : Ideal (𝓞 Qbar)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Absolute} (hg : IsArithFrobAt ℤ g Q)
    {α : PadicAlgCl ℓ} (hα : ∃ x ∈ Local.inv U.toRepresentation (Q.inertia Absolute),
      x ≠ 0 ∧ U.toRepresentation g x = α • x)
    (σ : PadicAlgCl ℓ →+* ℂ) : ‖σ α‖ = (p : ℝ)^j.val := by
  refine pure_norm hu (finite_split m _) hne Q hg ?_ σ
  obtain ⟨x,_,hx,he⟩ := hα
  change Module.End.eigenspace (U.toRepresentation g) α ≠ ⊥
  intro hh
  have hf : x ∈ Module.End.eigenspace (U.toRepresentation g) α :=
    Module.End.mem_eigenspace_iff.mpr he
  rw [hh] at hf
  exact hx hf

end
end Level23.Cell
