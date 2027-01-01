module
public import Level23.HZeroShift

/-! From pole-cleared numerators to meromorphic L-functions.
The unitary completion and the motivic completion use the same conductor
power evaluated at the unitary variable. We also compute the conversion
for the convention which uses N^(s/2) before shifting. -/
@[expose] public section
open Complex Topology Filter
namespace Level23.LineB
noncomputable section
open Reciprocity

theorem conductor_correction {N : ℝ} (hN : 0 < N) (w : ℤ) (s : ℂ) :
    (N : ℂ) ^ (s/2) = (N : ℂ) ^ ((w : ℂ)/4) * (N : ℂ) ^ ((s - w/2)/2) := by
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr hN.ne')]
  congr 1
  ring

def ordinaryM (w : ℤ) (t : ℕ) (L : ℂ → ℂ) (s : ℂ) :=
  L s / (s - w/2 - 1)^t

def completeM (w : ℤ) (t : ℕ) (Λ : ℂ → ℂ) (s : ℂ) :=
  Λ s / ((s - w/2) * (s - w/2 - 1))^t

theorem ordinaryM_mero (w : ℤ) (t : ℕ) {L : ℂ → ℂ} (hL : Differentiable ℂ L) :
    Meromorphic (ordinaryM w t L) := by
  have hm := entire_mero hL
  unfold ordinaryM
  fun_prop

theorem completeM_mero (w : ℤ) (t : ℕ) {Λ : ℂ → ℂ}
    (hΛ : Differentiable ℂ (fun z => Λ (z + w/2))) :
    Meromorphic (completeM w t Λ) := by
  have hm : Meromorphic Λ :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mp (entire_mero hΛ)
  unfold completeM
  fun_prop

variable {P : Type*}

/-- On the automorphic side the functions g and G can come from any
construction satisfying their half-plane specifications. -/
structure UnitaryL (B : P → ℂ → ℂ) (μ : Multiset ℂ) (N : ℝ) (g G : ℂ → ℂ) : Prop where
  ordinary : Meromorphic g
  completed : Meromorphic G
  finite : ∀ s : ℂ, 1 < s.re → HasProd (fun p => (B p s)⁻¹) (g s)
  arch : ∀ s : ℂ, 1 < s.re → G s = (N : ℂ)^(s/2) * gammaProduct μ s * g s

def ExactShift (w : ℤ) (t : ℕ) (L Λ g G : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, normal (ordinaryM w t L) s = normal g (s-w/2) ∧
    normal (completeM w t Λ) s = normal G (s-w/2)

theorem from_entire_numerators (w : ℤ) {t : ℕ} {L Λ : ℂ → ℂ} {N : ℝ}
    {η : ℂ} {μ : Multiset ℂ} {B : P → ℂ → ℂ}
    (hL : Differentiable ℂ L)
    (hp : ∀ z : ℂ, 1 < z.re → HasProd (fun v => (B v z)⁻¹)
        (L (z + w / 2) / (z - 1)^t))
    (hΛ : Completed B μ (Multiset.replicate t 0) N η (fun z => Λ (z + w / 2))) :
    (∃ g G, UnitaryL B μ N g G) ∧
    ∀ g G, UnitaryL B μ N g G → ExactShift w t L Λ g G := by
  let f := ordinaryM w t L
  let F := completeM w t Λ
  have hf : Meromorphic f := ordinaryM_mero w t hL
  have hF : Meromorphic F := completeM_mero w t hΛ.2.2.2.1
  have aux : UnitaryL B μ N (fun z => f (z + w/2)) (fun z => F (z + w/2)) := by
    refine ⟨by simpa using hf,by simpa using hF,?_,?_⟩
    · intro z hz
      simpa only [f,ordinaryM,add_sub_cancel_right] using hp z hz
    · intro z hz
      simpa only [F,f,ordinaryM,completeM,unpolar,add_sub_cancel_right] using
        unpolar_eval hΛ hz (hp z hz)
  refine ⟨⟨_,_,aux⟩,?_⟩
  intro g G hg
  let b := fun z : ℂ => (N : ℂ)^(z/2) * gammaProduct μ z
  apply meromorphic_shift w (fun p s => B p (s - w/2)) B (fun s => b (s - w/2)) b
    f g F G (fun _ _ => rfl) (fun _ _ => rfl) hf hg.ordinary hF hg.completed _
    (fun z hz => ⟨hg.finite z hz,hg.arch z hz⟩)
  intro s hs
  have hz : 1 < (s - w/2).re := by simp only [sub_re,div_ofNat_re,intCast_re]; linarith
  have a := aux.finite _ hz
  have c := aux.arch _ hz
  rw [sub_add_cancel] at a c
  exact ⟨a,c⟩

end
end Level23.LineB
