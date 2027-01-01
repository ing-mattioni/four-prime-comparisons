module
public import Level23.FamClassSum
public import Level23.FamThetaLaw
public import Level23.FamCompletion
public import Level23.FamLocalNebentypus
public import Level23.FamLatticeDiscr

/-! The complex ideal theta series and the entire continuation. -/
@[expose] public section
open NumberField UpperHalfPlane OMA.Mo131814
open scoped Classical nonZeroDivisors
namespace Level23.Artin.CubicFamily
noncomputable section

namespace Form
variable {N : ℝ} (f : Form N)
theorem expansion_complex (hn : 0 < N) (z : ℍ)
    (hfin : ∀ n : ℕ, 0 < n → Finite {p : ℤ × ℤ // f.value p = (n:ℤ)}) :
    HasSum (fun n : ℕ => (f.count n : ℂ) * qOne z ^ n)
      (f.theta z) := by
  let φ := fun p => (f.value p).toNat
  have hφ (p : ℤ × ℤ) (n : ℕ) : φ p = n ↔ f.value p = (n:ℤ) := by
    have := f.nonneg hn p
    unfold φ
    omega
  have hh : HasSum (fun p => f.thetaTerm p z) (f.theta z) :=
    (f.theta_summable hn z).hasSum
  have e := (Equiv.sigmaFiberEquiv φ).hasSum_iff.mpr hh
  refine e.sigma fun n => ?_
  let g : {p // φ p = n} ≃ {p : ℤ × ℤ // f.value p = (n:ℤ)} :=
    Equiv.subtypeEquivRight (fun p => hφ p n)
  have hf : Finite {p : ℤ × ℤ // f.value p = (n:ℤ)} := by
    rcases eq_or_ne n 0 with rfl|h
    · simp [f.vanishes hn]
      exact Finite.of_injective (fun _ => ()) (by intro a b _; exact Subtype.ext (a.property.trans b.property.symm))
    exact hfin n (Nat.pos_of_ne_zero h)
  let _ := Fintype.ofFinite {p : ℤ × ℤ // f.value p = (n:ℤ)}
  rw [← g.symm.hasSum_iff]
  have hv := hasSum_fintype (fun _ : {p : ℤ × ℤ // f.value p = (n:ℤ)} =>
      qOne z ^ n)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hv
  refine hv.congr_fun ?_
  intro p
  change f.thetaTerm p.val z = _
  rw [thetaTerm,p.property,Int.cast_natCast,qOne,Function.Periodic.qParam,← Complex.exp_nat_mul]
  simp only [Complex.ofReal_one,div_one,mul_comm (n : ℂ)]
end Form

namespace Lattices
variable {K : Type} [Field K] [NumberField K]
variable (c : ClassGroup (𝓞 K) →* ℂ)
variable {N : ℝ} (l : Lattices K N) {m : Parameter} {D : ℤ}

theorem theta_lattices (hn : 0 < N) (hc : c ≠ 1) (h : LocalEquality m D c) (z : ℍ) :
    (∑ d, c d * (l.form d).theta z) = (Nat.card (𝓞 K)ˣ : ℂ) * theta m D z := by
  have hs := hasSum_sum (s := Finset.univ) fun d _ =>
    ((l.form d).expansion_complex hn z (l.finite d)).mul_left (c d)
  apply hs.unique
  refine ((theta_sum m D z).mul_left (Nat.card (𝓞 K)ˣ : ℂ)).congr_fun ?_
  intro n
  simp only [← mul_assoc, ← Finset.sum_mul,coefficients c l hn hc h]

include l in
theorem theta_bound (hn : 0 < N) (hc : c ≠ 1) (h : LocalEquality m D c) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℍ, ‖theta m D z‖ ≤ B * (1 + 1/z.im) := by
  choose b hb h' using fun d => (l.form d).theta_bound hn
  let _ := l.units
  have hu : 1 ≤ (Nat.card (𝓞 K)ˣ : ℝ) := by exact_mod_cast Nat.card_pos (α := (𝓞 K)ˣ)
  let B := ∑ d, ‖c d‖ * b d
  have hB : 0 ≤ B := Finset.sum_nonneg fun d _ => mul_nonneg (norm_nonneg _) (hb d).le
  refine ⟨B+1,by positivity,fun z => ?_⟩
  have hz := z.im_pos
  calc
    _ ≤ ‖(Nat.card (𝓞 K)ˣ : ℂ) * theta m D z‖ := by
      rw [norm_mul,Complex.norm_natCast]
      exact le_mul_of_one_le_left (norm_nonneg _) hu
    _ ≤ B * (1+1/z.im) := by
      rw [← l.theta_lattices c hn hc h z]
      refine (norm_sum_le _ _).trans ?_
      unfold B
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h' d z) (norm_nonneg _)
    _ ≤ (B+1) * (1+1/z.im) := by gcongr; linarith

end Lattices

variable (m : Parameter) {a D : ℤ}
theorem family_lattices (he : a ^ 2 * D = Δ m) (hs : Squarefree D) :
    Nonempty (Lattices (E m) D.natAbs) := by
  have := imaginary m
  apply Lattices.exists_forms _ (quadratic m)
  rw [Lattice.discriminant_eq m he hs]
  have h := negative_factor m he
  exact_mod_cast (show D = - (D.natAbs:ℤ) by omega)

theorem family_inversion (he : a ^ 2 * D = Δ m) (hs : Squarefree D)
    {c : ClassGroup (𝓞 (E m)) →* ℂ} (hc : c ≠ 1) (h : LocalEquality m D c) :
    Inverts m D D.natAbs := by
  have hn : 0 < (D.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (negative_factor m he).ne
  obtain ⟨l⟩ := family_lattices m he hs
  exact fun _ ht => l.vertical_inversion c hn hc h ht

end
end Level23.Artin.CubicFamily
