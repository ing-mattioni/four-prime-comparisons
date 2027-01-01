module
public import Level23.FamLatticeBinary
public import Level23.FamBinary

/-! Separating the ideal theta series into ordinary theta series of
lattices. The common constant term vanishes by character orthogonality. -/
@[expose] public section
open NumberField
open scoped Classical nonZeroDivisors
namespace Level23.Artin.CubicFamily
noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable (c : ClassGroup (𝓞 K) →* ℂ)

theorem class_sum_zero (h : c ≠ 1) : ∑ d, c d = 0 := by
  obtain ⟨d,hd⟩ : ∃ d, c d ≠ 1 := by
    by_contra! h'
    exact h (MonoidHom.ext h')
  have e := Equiv.sum_comp (Equiv.mulLeft d) c
  simp only [Equiv.coe_mulLeft,map_mul,← Finset.mul_sum] at e
  exact (mul_eq_zero.mp (show (c d - 1) * (∑ e, c e) = 0 by
    rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr hd)

theorem theta_split (n : ℕ) (hn : 0 < n) :
    thetaCoeff c n = ∑ d, c d * (Nat.card (Lattice.Ideals d n) : ℂ) := by
  let S : Finset (Ideal (𝓞 K)) := (Ideal.finite_setOfPred_absNorm_eq n).toFinset
  have hnz (I : S) : I.val ≠ 0 := by
    have h : Ideal.absNorm I.val = n := by exact (Set.Finite.mem_toFinset (Ideal.finite_setOfPred_absNorm_eq n)).mp I.property
    intro he
    rw [he,map_zero] at h
    omega
  let U (I : S) : (Ideal (𝓞 K))⁰ := ⟨I.val,mem_nonZeroDivisors_of_ne_zero (hnz I)⟩
  let g (I : S) := ClassGroup.mk0 (U I)
  change ∑ I ∈ S, classValue c I = _
  rw [← Finset.sum_coe_sort, ← Finset.sum_fiberwise (g := g)]
  refine Finset.sum_congr rfl fun d _ => ?_
  let T := Finset.univ.filter fun I : S => g I = d
  have he : T.card = Nat.card (Lattice.Ideals d n) := by
    let e : T ≃ Lattice.Ideals d n := {
      toFun := fun I => ⟨U I.val,by exact (Set.Finite.mem_toFinset (Ideal.finite_setOfPred_absNorm_eq n)).mp I.val.property,
        (Finset.mem_filter.mp I.property).2⟩
      invFun := fun I => ⟨⟨I.val.val, by exact (Set.Finite.mem_toFinset (Ideal.finite_setOfPred_absNorm_eq n)).mpr I.property.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.property.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [← he,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun I hI => ?_
  exact (classValue_mk c (U I)).trans (congrArg c (Finset.mem_filter.mp hI).2)

structure Lattices (K : Type) [Field K] [NumberField K] (N : ℝ) where
  form : ClassGroup (𝓞 K) → Form N
  finite : ∀ d (n : ℕ), 0 < n → Finite {p // (form d).value p = (n:ℤ)}
  counted : ∀ d (n : ℕ), 0 < n →
    (form d).count n = Nat.card (𝓞 K)ˣ * Nat.card (Lattice.Ideals d n)
  units : Finite (𝓞 K)ˣ

namespace Lattices
variable {N : ℝ} (l : Lattices K N) {m : Parameter} {D : ℤ}

theorem coefficients (hn : 0 < N) (hc : c ≠ 1) (h : LocalEquality m D c) (n : ℕ) :
    (∑ d, c d * ((l.form d).count n : ℂ)) = (Nat.card (𝓞 K)ˣ : ℂ) * fourier m D n := by
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · simp [Form.count_zero _ hn, fourier_zero, class_sum_zero c hc]
  rw [← theta_coefficients m D h,theta_split c n hp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [l.counted _ _ hp,Nat.cast_mul,mul_left_comm]

theorem comparison (hn : 0 < N) (hc : c ≠ 1) (h : LocalEquality m D c) {t : ℝ} (ht : 0 < t) :
    (∑ d, c d * ((l.form d).sum t : ℂ)) = (Nat.card (𝓞 K)ˣ : ℂ) * vertical m D t := by
  have hs := hasSum_sum (s := Finset.univ) fun d _ =>
    ((l.form d).expansion hn ht (l.finite d)).mul_left (c d)
  apply hs.unique
  refine ((vertical_sum m D ht).mul_left (Nat.card (𝓞 K)ˣ : ℂ)).congr_fun ?_
  intro n
  simp only [← mul_assoc, ← Finset.sum_mul,coefficients c l hn hc h]

include l in
theorem vertical_inversion (hn : 0 < N) (hc : c ≠ 1) (h : LocalEquality m D c)
    {t : ℝ} (ht : 0 < t) :
    vertical m D (1/(N*t)) = (↑(Real.sqrt N * t) : ℂ) * vertical m D t := by
  let _ := l.units
  have hu : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  apply mul_left_cancel₀ hu
  rw [← l.comparison c hn hc h (by positivity), mul_left_comm, ← l.comparison c hn hc h ht,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [(l.form d).inversion hn ht, Complex.ofReal_mul,mul_left_comm]

theorem exists_forms (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hN : (NumberField.discr K : ℝ) = -N) :
    Nonempty (Lattices K N) := by
  choose A B C ha hd h using Lattice.binary K hK
  have he (d) : 4 * (A d : ℝ) * C d - (B d : ℝ)^2 = N := by
    have hh := congrArg (Int.cast : ℤ → ℝ) (hd d)
    rw [hN] at hh
    push_cast at hh
    linarith
  exact ⟨⟨fun d => ⟨A d,B d,C d,ha d,he d⟩,fun d n hn => (h d n hn).1,
    fun d n hn => (h d n hn).2,Lattice.units_finite K hK⟩⟩

end Lattices
end
end Level23.Artin.CubicFamily
