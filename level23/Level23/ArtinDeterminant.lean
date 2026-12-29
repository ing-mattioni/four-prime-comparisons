module
public import Level23.Artin

/-! Any coordinates on the inertia invariants give the same Artin
denominator. We compare coordinate spaces by their common image and
conjugate the induced endomorphisms before taking characteristic polynomials. -/

@[expose] public section

open NumberField Polynomial
namespace Level23.Artin

/-- Evaluation of the reverse characteristic polynomial gives det(1 − zM). -/
theorem eval_rev_det {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    M.charpolyRev.eval z = Matrix.det (1 - z • M) := by
  rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [RingHom.mapMatrix_apply, h] <;> exact mul_comm _ _

/-- Every matrix of a Frobenius lift on the full inertia-fixed subspace
has this denominator, with no restriction on the chosen coordinate type's size. -/
theorem local_matrix_charpoly (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 K))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : G} (hg : IsArithFrobAt ℤ g Q)
    {d : ℕ} (B : (Fin d → ℂ) →ₗ[ℂ] V) (M : Matrix (Fin d) (Fin d) ℂ)
    (hi : Function.Injective B) (hf : ∀ v, Fixed Q v ↔ ∃ x, B x = v)
    (he : ∀ x, rho g (B x) = B (M.mulVec x)) :
    M.charpolyRev = (etaEuler p).map (Int.castRingHom ℂ) := by
  obtain ⟨B', M', hi', hf', he', hc⟩ := local_factor p Q hg
  have hr : LinearMap.range B = LinearMap.range B' := by
    ext v
    rw [LinearMap.mem_range, LinearMap.mem_range, ← hf, ← hf']
  let E := ((LinearEquiv.ofInjective B hi).trans (LinearEquiv.ofEq _ _ hr)).trans
    (LinearEquiv.ofInjective B' hi').symm
  have hE (x) : B' (E x) = B x := by
    simp [E]
  have hconj : E.conj M.toLin' = M'.toLin' := by
    apply LinearMap.ext
    intro x
    apply hi'
    change B' (E (M.mulVec (E.symm x))) = B' (M'.mulVec x)
    rw [hE, ← he, ← hE,
      LinearEquiv.apply_symm_apply, he']
  rw [← hc, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, ← Matrix.charpoly_toLin',
    ← Matrix.charpoly_toLin', ← E.charpoly_conj M.toLin', hconj]

end Level23.Artin
