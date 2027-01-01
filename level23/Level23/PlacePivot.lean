module
public import Level23.PlaceUniform

/-! Elementary divisors for $\mathrm{GL}_2(\mathbb Q_p)$ via the largest matrix entry. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

def weylP (v : Place) : G (localRing v) where
  val := !![0,1;1,0]
  inv := !![0,1;1,0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def moveP (v : Place) (i : Fin 2) : G (localRing v) :=
  if i = 1 then 1 else weylP v

variable {v : Place}

private theorem moveP_mem (hv : v ≠ place23) (i : Fin 2) : moveP v i ∈ levelP v := by
  unfold moveP
  split
  · exact (levelP v).one_mem
  apply (levelP_away hv _).mpr
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [weylP]

private theorem moveP_apply (g : G (localRing v)) (i j k l : Fin 2) :
    (moveP v i * g * moveP v j) k l =
      g (if i = 1 then k else 1 - k) (if j = 1 then l else 1 - l) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [moveP,weylP,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

theorem pivotP (hv : v ≠ place23) (g : G (localRing v)) :
    ∃ k l : levelP v, ∀ i j, ‖(k.val * g * l.val) i j‖ ≤ ‖(k.val * g * l.val) 1 1‖ := by
  obtain ⟨⟨a,b⟩,_,hs⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun ij => ‖g ij.1 ij.2‖) Finset.univ_nonempty
  refine ⟨⟨_,moveP_mem hv a⟩,⟨_,moveP_mem hv b⟩,fun i j => ?_⟩
  rw [moveP_apply,moveP_apply,
    show (if a = 1 then (1:Fin 2) else 1 - 1) = a by fin_cases a <;> decide,
    show (if b = 1 then (1:Fin 2) else 1 - 1) = b by fin_cases b <;> decide]
  exact hs (_,_) (Finset.mem_univ _)

theorem unit_decomposeP (u : (localRing v)ˣ) (hu : ‖u.val‖ ≤ 1) :
    ∃ (t : (localRing v)ˣ) (n : ℕ), ‖t.val‖ = 1 ∧ u = t * uniformizer v ^ n := by
  have hn := (Padic.norm_le_one_iff_val_nonneg _).mp hu
  let n := u.val.valuation.toNat
  refine ⟨u / uniformizer v ^ n,n,?_,(div_mul_cancel _ _).symm⟩
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,uniformizer_val,norm_div,
    Padic.norm_p_pow, show (n : ℤ) = _ from Int.toNat_of_nonneg hn,
    ← Padic.norm_eq_zpow_neg_valuation u.ne_zero,div_self (norm_ne_zero_iff.mpr u.ne_zero)]

theorem scale_mulP {R : Type} [CommRing R] (a b c d : Rˣ) :
    scale (a * c) (b * d) = scale a b * scale c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scale,Matrix.mul_apply,Fin.sum_univ_two]

theorem compact_scaleP (hv : v ≠ place23) (t : (localRing v)ˣ) (ht : ‖t.val‖ = 1) :
    scale t 1 ∈ levelP v := by
  apply (levelP_away hv _).mpr
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [scale,ht]

theorem compact_upperP (hv : v ≠ place23) (t : localRing v) (ht : ‖t‖ ≤ 1) :
    upper t ∈ levelP v := by
  apply (levelP_away hv _).mpr
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [upper,ht]

theorem compact_lowerP (hv : v ≠ place23) (t : localRing v) (ht : ‖t‖ ≤ 1) :
    lower t ∈ levelP v := by
  apply (levelP_away hv _).mpr
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [lower,ht]

end
end Level23.Adelic
