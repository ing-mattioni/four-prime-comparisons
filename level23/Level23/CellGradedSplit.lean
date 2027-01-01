module
public import Level23.CellGradedSimple

/-! Polynomial interpolation in a Frobenius power isolates a single
coordinate of every stable subspace, without irreducibility. -/
@[expose] public section
open Representation
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin LineB.Tate

variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {ρ : Representation k Absolute V} {ℓ r : ℕ} [Fact ℓ.Prime] {i : ℤ_[ℓ] →+* k}
    (hρ : (Set.range ρ).Finite)
    (W : Subrepresentation (graded ρ ℓ r i))

include hρ in
theorem isolate (x : Fin (r+1) → V) (hx : x ∈ W) (j : Fin (r+1)) :
    Pi.single j (x j) ∈ W := by
  obtain ⟨g,a,ha,hg⟩ := scalar_frobenius ρ ℓ i hρ
  let c : Fin (r+1) → k := fun b => (a:k)^b.val
  have hc : Function.Injective c := by
    intro b d h
    apply Fin.ext
    apply Nat.pow_right_injective ha
    dsimp [c] at h
    exact_mod_cast h
  have step (s : Finset (Fin (r+1))) (hj : j ∉ s) :
      ∃ y ∈ W, y j = x j ∧ ∀ b ∈ s, y b = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,rfl,by simp⟩
    | @insert b s _ ih =>
      rw [Finset.mem_insert,not_or] at hj
      obtain ⟨y,hy,hyj,hys⟩ := ih hj.2
      let z := (c j - c b)⁻¹ • (graded ρ ℓ r i g y - c b • y)
      have hz (d : Fin (r+1)) : z d = (c j - c b)⁻¹ • ((c d - c b) • y d) := by
        dsimp only [z,Pi.smul_apply,Pi.sub_apply]
        rw [graded_apply,hg,sub_smul]
      refine ⟨z,W.toSubmodule.smul_mem _ (W.toSubmodule.sub_mem
        (W.apply_mem_toSubmodule _ hy) (W.toSubmodule.smul_mem _ hy)),?_,?_⟩
      · rw [hz,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr (hc.ne hj.1)),one_smul,hyj]
      intro d hd
      rw [hz]
      rcases Finset.mem_insert.mp hd with rfl|hd
      · simp
      simp [hys _ hd]
  obtain ⟨y,hy,hyj,hys⟩ := step (Finset.univ.erase j) (by simp)
  have he : Pi.single j (x j) = y := by
    funext b
    by_cases h : b = j
    · subst b; simp [hyj]
    · simp [h,hys b (by simp [h])]
  exact he.symm ▸ hy

def piece (j : Fin (r+1)) : Subrepresentation ρ :=
  twistLattice ρ (MonoidHom.id Absolute) (power ℓ j.val i)
      Function.surjective_id (project W j).range

include hρ in
theorem graded_split (x : Fin (r+1) → V) :
    x ∈ W ↔ ∀ j, x j ∈ piece W j := by
  constructor
  · intro hx j
    exact ⟨⟨x,hx⟩,rfl⟩
  intro h
  have hm (j : Fin (r+1)) : Pi.single j (x j) ∈ W.toSubmodule := by
    obtain ⟨v,hv⟩ := h j
    change v.val j = x j at hv
    rw [← hv]
    exact isolate hρ W _ v.property j
  have he : ∑ j : Fin (r+1), Pi.single j (x j) = x := by
    funext b
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he]
  exact W.toSubmodule.sum_mem fun j _ => hm j

end
end Level23.Cell
