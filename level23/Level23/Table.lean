module
public import Level23.Comparison
@[expose] public section
open OMA.S_mo_131814 OMA.Mo131814
namespace Level23

theorem T2_action :
    heckeSum 2 (by decide) square = mixed ∧
    heckeSum 2 (by decide) mixed = square - mixed := by
  have ha := coordinates
  have hm (n : ℕ) := (ha n).1
  have hv (n : ℕ) := (ha n).2
  have hs (n : ℕ) : fourierCoeff (square - mixed : S23) n =
      fourierCoeff square n - fourierCoeff mixed n := congr_fun (map_sub coeffMap square mixed) n
  obtain ⟨h1,h2,h4,h8⟩ := etaCoeff_values
  constructor
  · rw [square_eq_eta, mixed_eq_T2]
  · apply coeff_ext <;> rw [heckeSum_coeff, hs] <;> norm_num [hecke, hm, hv, h1,h2,h4,h8]

theorem basis_expansion (f : S23) :
    f = fourierCoeff f 1 • mixed + (fourierCoeff f 1 + fourierCoeff f 2) • square := by
  obtain ⟨h1,h2,h4,_⟩ := etaCoeff_values
  have hm (n : ℕ) := (coordinates n).1
  have hv (n : ℕ) := (coordinates n).2
  apply coeff_ext <;> rw [coeff_add, coeff_smul, coeff_smul, hm, hv] <;>
    norm_num [h1,h2,h4]

def Row (p : ℕ) (u v : ℤ) : Prop :=
  fourierCoeff mixed p = (u : ℂ) ∧ fourierCoeff square p = (v : ℂ)

private theorem from_work (p : ℕ) (u v : ℤ)
    (hu : etaWork (2*p) (2*p) + (if 2 ∣ p then 2 * etaWork (p/2) (p/2) else 0) = u)
    (hv : etaWork p p = v) : Row p u v := by
  unfold Row
  rw [(coordinates p).1, (coordinates p).2]
  simp only [etaCoeff, etaWork_eq, hu, hv, and_self]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem coefficient_table :
    Row 2 (-1) 1 ∧ Row 3 1 (-2) ∧ Row 5 (-2) 2 ∧ Row 7 0 2 ∧ Row 13 3 0 := by
  exact ⟨from_work _ _ _ (by decide +kernel) (by decide +kernel),
    from_work _ _ _ (by decide +kernel) (by decide +kernel),
    from_work _ _ _ (by decide +kernel) (by decide +kernel),
    from_work _ _ _ (by decide +kernel) (by decide +kernel),
    from_work _ _ _ (by decide +kernel) (by decide +kernel)⟩

end Level23
