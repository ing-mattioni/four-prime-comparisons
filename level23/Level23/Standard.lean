module
public import Mathlib

@[expose] public section

/-!
# Integral model of the standard representation of S₃

The augmentation lattice is the plane of coordinate sum zero. Its columns
in the basis e₀ − e₂, e₁ − e₂ are obtained by keeping the first two
coordinates of e_{s(j)} − e_{s(2)}. There are just six permutations.
-/

namespace Level23.Artin

def actionMatrix (s : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    (if s j.castSucc = i.castSucc then (1 : ℤ) else 0) -
    (if s 2 = i.castSucc then 1 else 0)

set_option maxHeartbeats 1000000 in
/-- Standard integral representation on the augmentation lattice. -/
def std : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := actionMatrix
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

theorem std_apply (s : Equiv.Perm (Fin 3)) (i j : Fin 2) :
    std s i j = (if s j.castSucc = i.castSucc then (1 : ℤ) else 0) -
      (if s 2 = i.castSucc then 1 else 0) := rfl

set_option maxHeartbeats 1000000 in
theorem std_injective : Function.Injective std := by
  change ∀ s t : Equiv.Perm (Fin 3), std s = std t → s = t
  decide +kernel

theorem std_trace (s : Equiv.Perm (Fin 3)) :
    (std s).trace = ((Finset.univ.filter (fun i ↦ s i = i)).card : ℤ) - 1 := by
  revert s
  decide +kernel

theorem std_det (s : Equiv.Perm (Fin 3)) :
    (std s).det = if (Finset.univ.filter (fun i ↦ s i = i)).card = 1 then -1 else 1 := by
  rw [Matrix.det_fin_two]
  revert s
  decide +kernel

/-- No complex line is invariant under both generating transpositions. -/
theorem std_no_line (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ¬ ∀ s : Equiv.Perm (Fin 3), ∃ c : ℂ,
      ((std s).map (Int.castRingHom ℂ)).mulVec v = c • v := by
  intro h
  obtain ⟨c, hc⟩ := h (Equiv.swap 0 1)
  obtain ⟨d, hd⟩ := h (Equiv.swap 1 2)
  have hc' : std (Equiv.swap 0 1) = !![(0 : ℤ), 1; 1, 0] := by decide +kernel
  have hd' : std (Equiv.swap 1 2) = !![(1 : ℤ), 0; -1, -1] := by decide +kernel
  rw [hc'] at hc
  rw [hd'] at hd
  have hc₀ : v 1 = c * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
  have hc₁ : v 0 = c * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
  have hd₀ : v 0 = d * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hd 0
  have hd₁ : -v 0 + -v 1 = d * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hd 1
  by_cases hx : v 0 = 0
  · have hy : v 1 = 0 := by rw [hc₀, hx, mul_zero]
    apply hv
    funext j
    fin_cases j <;> simp [hx, hy]
  have hdone : d = 1 := mul_right_cancel₀ hx (by rw [← hd₀, one_mul])
  rw [hdone] at hd₁
  apply hx
  linear_combination (2 * hc₀ + 4 * hc₁ + (1 - 2 * c) * hd₁) / 3

/-- For a transposition the inertia invariants have complex dimension one. -/
theorem std_fixed_line (s : Equiv.Perm (Fin 3))
    (hs : (Finset.univ.filter (fun i ↦ s i = i)).card = 1) :
    ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ v : Fin 2 → ℂ,
      ((std s).map (Int.castRingHom ℂ)).mulVec v = v ↔ ∃ c : ℂ, v = c • w := by
  have matrices : std s = !![(0 : ℤ), 1; 1, 0] ∨
      std s = !![(-1 : ℤ), -1; 0, 1] ∨ std s = !![(1 : ℤ), 0; -1, -1] := by
    revert s
    decide +kernel
  rcases matrices with ha | ha | ha
  · rw [ha]
    refine ⟨![1, 1], ?_, fun v ↦ ?_⟩
    · exact fun h ↦ one_ne_zero (show (1 : ℂ) = 0 from congrFun h 0)
    constructor
    · intro h
      have hy : v 1 = v 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
      exact ⟨v 0, by simp [funext_iff, Fin.forall_fin_two, hy]⟩
    · rintro ⟨c, rfl⟩
      simp
  · rw [ha]
    refine ⟨![1, -2], ?_, fun v ↦ ?_⟩
    · exact fun h ↦ one_ne_zero (show (1 : ℂ) = 0 from congrFun h 0)
    constructor
    · intro h
      have hx : -v 0 + -v 1 = v 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
      refine ⟨v 0, funext (Fin.forall_fin_two.mpr ⟨by simp, ?_⟩)⟩
      change v 1 = v 0 * (-2)
      linear_combination -hx
    · rintro ⟨c, rfl⟩
      simp [funext_iff, Fin.forall_fin_two]
      ring
  · rw [ha]
    refine ⟨![-2, 1], ?_, fun v ↦ ?_⟩
    · exact fun h ↦ one_ne_zero (show (1 : ℂ) = 0 from congrFun h 1)
    constructor
    · intro h
      have hy : -v 0 + -v 1 = v 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
      refine ⟨v 1, funext (Fin.forall_fin_two.mpr ⟨?_, by simp⟩)⟩
      change v 0 = v 1 * (-2)
      linear_combination -hy
    · rintro ⟨c, rfl⟩
      simp [funext_iff, Fin.forall_fin_two]
      ring

variable {G : Type*} [Monoid G]

/-- Pull the complex standard representation back along a permutation action. -/
noncomputable def complexStd (π : G →* Equiv.Perm (Fin 3)) :
    Representation ℂ G (Fin 2 → ℂ) where
  toFun g := Matrix.toLinAlgEquiv' ((Int.castRingHom ℂ).mapMatrix (std (π g)))
  map_one' := by rw [map_one, map_one, map_one, map_one]
  map_mul' g h := by rw [map_mul, map_mul, map_mul, map_mul]

theorem complexStd_apply (π : G →* Equiv.Perm (Fin 3)) (g : G) (v : Fin 2 → ℂ) :
    complexStd π g v = ((std (π g)).map (Int.castRingHom ℂ)).mulVec v := rfl

/-- A proper nonzero subrepresentation in dimension two would be a line. -/
theorem complexStd_irreducible (π : G →* Equiv.Perm (Fin 3)) (hπ : Function.Surjective π) :
    (complexStd π).IsIrreducible := by
  let : Nontrivial (Subrepresentation (complexStd π)) := by
    refine ⟨⊥, ⊤, fun h ↦ ?_⟩
    exact (bot_ne_top : (⊥ : Submodule ℂ (Fin 2 → ℂ)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  by_contra ht
  have hb' : W.toSubmodule ≠ ⊥ := fun h ↦ hW (Subrepresentation.toSubmodule_injective h)
  have ht' : W.toSubmodule ≠ ⊤ := fun h ↦ ht (Subrepresentation.toSubmodule_injective h)
  have hdim : Module.finrank ℂ W.toSubmodule = 1 := by
    have hu := Submodule.finrank_lt ht'
    have hl := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hb')
    rw [Module.finrank_pi, Fintype.card_fin] at hu
    rw [finrank_bot] at hl
    omega
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hdim
  apply std_no_line v.val (fun he ↦ hv (Subtype.ext he))
  intro s
  obtain ⟨g, rfl⟩ := hπ s
  obtain ⟨c, hc⟩ := hspan ⟨complexStd π g v.val, W.apply_mem_toSubmodule g v.property⟩
  exact ⟨c, congrArg Subtype.val hc.symm⟩

end Level23.Artin
