module
public import Level23.CellLocal

/-! Gluing all weights to a single Euler product. Reflection pairs the
weight-2j and weight-2(r-j) factors and gives the centre (r+1)/2. -/
@[expose] public section
open NumberField Polynomial Complex Filter Topology
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split Reciprocity

def shifts (r : ℕ) (f : ℂ → ℂ) (s : ℂ) := ∏ j ∈ Finset.range (r+1), f (s - j)

theorem shifts_zero (f : ℂ → ℂ) : shifts 0 f = f := by
  funext s
  simp [shifts]

theorem shifts_meromorphic (r : ℕ) {f : ℂ → ℂ} (h : Meromorphic f) :
    Meromorphic (shifts r f) := by
  induction r with
  | zero => simpa [shifts_zero] using h
  | succ r ih =>
    have H : Meromorphic (fun s : ℂ => f (s - ((r+1 : ℕ) : ℂ))) := by simpa using h
    rw [show shifts (r+1) f = (shifts r f) * fun s : ℂ => f (s - ((r+1 : ℕ) : ℂ)) by
      funext s; rw [shifts,Finset.prod_range_succ]; rfl]
    exact ih.mul H

theorem reflection {f : ℂ → ℂ} (hf : ∀ s, f (1 - s) = f s) (r : ℕ) (s : ℂ) :
    shifts r f (r + 1 - s) = shifts r f s := by
  unfold shifts
  refine Finset.prod_bij' (fun j _ => r-j) (fun j _ => r-j)
    (fun j _ => Finset.mem_range.mpr (by omega)) (fun j _ => Finset.mem_range.mpr (by omega))
    (fun j hj => by simp only [Finset.mem_range] at hj; omega)
    (fun j hj => by simp only [Finset.mem_range] at hj; omega) ?_
  intro j hj
  rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),← hf (s - _)]
  congr 1
  ring

theorem cells_local (D : Factors) (r : ℕ) (s : ℂ) (p : Nat.Primes) :
    (cells r D).localValue s p = ∏ j ∈ Finset.range (r+1), D.localValue (s - j) p := by
  change (evalRingHom _ (∏ j ∈ Finset.range (r+1), (tate D j).poly p))⁻¹ = _
  rw [map_prod,← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ => local_shift D j s p

theorem right_region {s : ℂ} {r j : ℕ} (hs : r + 1 < s.re)
    (hj : j ∈ Finset.range (r+1)) : 1 < (s - j).re := by
  have hjr : (j : ℝ) ≤ r := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  apply in_region
  linarith

theorem cells_continues {D : Factors} {f Λ : ℂ → ℂ} (h : D.Continues f Λ) (r : ℕ) :
    Continuation r (cells r D) (shifts r f) (shifts r Λ) := by
  refine ⟨shifts_meromorphic r h.ordinary,shifts_meromorphic r h.completed,?_,?_⟩
  · intro s hs
    rw [show (cells r D).localValue s = _ from funext (cells_local D r s)]
    exact hasProd_prod (f := fun j => D.localValue (s - (j : ℕ)))
      (a := fun j => f (s - (j : ℕ))) (s := Finset.range (r+1))
      fun j hj => h.product _ (right_region hs hj)
  · intro s hs
    simp only [cells,tate,shifts]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj => h.completion _ (right_region hs hj)

theorem shift_germs {f g : ℂ → ℂ} (h : ∀ s, f =ᶠ[𝓝[≠] s] g) (r : ℕ) (s : ℂ) :
    shifts r f =ᶠ[𝓝[≠] s] shifts r g := by
  have ht (j : ℕ) : (fun z : ℂ => f (z - j)) =ᶠ[𝓝[≠] s] (fun z => g (z - j)) := by
    apply (h (s-j)).comp_tendsto
    refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.sub continuous_const).continuousAt.tendsto :
      Tendsto (fun z => z - (j : ℂ)) (𝓝 s) (𝓝 (s-j))).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun e => hz (sub_left_inj.mp e)
  induction r with
  | zero => simpa [shifts_zero] using h s
  | succ r ih =>
    filter_upwards [ih,ht (r+1)] with z hz h'
    simp only [shifts,Finset.prod_range_succ (n := r+1)]
    exact congrArg₂ (· * ·) hz h'

end
end Level23.Cell
