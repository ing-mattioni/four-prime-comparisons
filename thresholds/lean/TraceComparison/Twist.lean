import TraceComparison.ComplexPair

/-!
# An eighth-order twist of the mixed pair

On GL₂(F₃) × ℤ/8ℤ, twist only the dihedral representation by the character
sending 1 to (1 + i)/√2. The two real character values preserve one of the
two signed comparisons. For each of the other six values, a match forces
both traces to vanish. We count the disagreement using the complex matrices.
-/

noncomputable section
namespace TraceComparison.Twist
open TraceComparison.Cubic TraceComparison.ComplexPair

/-! ### The order-eight character -/

def zeta : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

theorem zeta_sq : zeta ^ 2 = Complex.I := by
  rw [zeta, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num [add_sq, Complex.I_sq]

theorem zeta_four : zeta ^ 4 = -1 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, zeta_sq, Complex.I_sq]

theorem zeta_eight : zeta ^ 8 = 1 := by
  rw [show 8 = 4 * 2 by rfl, pow_mul, zeta_four]
  norm_num

def chi (j : Fin 8) : ℂ := zeta ^ j.val

theorem chi_zero : chi 0 = 1 := pow_zero _

theorem chi_four : chi 4 = -1 := zeta_four

theorem chi_ne_zero (j : Fin 8) : chi j ≠ 0 := by
  have hn : zeta ≠ 0 := by
    intro h
    have H := zeta_eight
    simp [h] at H
  exact pow_ne_zero _ hn

theorem chi_add (j k : Fin 8) : chi (j + k) = chi j * chi k := by
  unfold chi
  rw [Fin.val_add, ← pow_add]
  set m := j.val + k.val
  calc
    _ = zeta ^ (m % 8) * (zeta ^ 8) ^ (m / 8) := by simp [zeta_eight]
    _ = zeta ^ m := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem chi_sq_one (j : Fin 8) : chi j ^ 2 = 1 ↔ j = 0 ∨ j = 4 := by
  constructor
  · intro h
    rw [chi, pow_right_comm, zeta_sq] at h
    have he := congrArg Complex.re h
    by_contra hn
    have hn0 : j.val ≠ 0 := fun e => hn (Or.inl (Fin.ext e))
    have hn4 : j.val ≠ 4 := fun e => hn (Or.inr (Fin.ext e))
    have hj : j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 := by
      omega
    rcases hj with e | e | e | e | e | e <;>
      norm_num [e, pow_succ, Complex.mul_re, Complex.mul_im] at he
  · rintro (rfl | rfl) <;> norm_num [chi_zero, chi_four]

theorem chi_eq_one (j : Fin 8) : chi j = 1 ↔ j = 0 := by
  constructor
  · intro h
    rcases (chi_sq_one j).mp (by simp [h]) with e | e
    · exact e
    · rw [e, chi_four] at h
      norm_num at h
  · rintro rfl
    exact chi_zero

/-! ### Product group and twisted matrix representations -/

abbrev Element := Mat ℕ × Fin 8

def elements : List Element := gl ×ˢ List.finRange 8

theorem mem_elements (a : Element) : a ∈ elements ↔ a.1 ∈ gl := by
  cases a
  simp [elements]

theorem elements_nodup : elements.Nodup := gl_nodup.product (List.nodup_finRange _)

theorem elements_length : elements.length = 384 := by
  rw [elements, List.length_product, gl_length, List.length_finRange]

def product (a b : Element) : Element := (mul3 a.1 b.1, a.2 + b.2)

theorem product_mem {a b : Element} (ha : a ∈ elements) (hb : b ∈ elements) :
    product a b ∈ elements :=
  (mem_elements _).mpr (mul3_mem ((mem_elements _).mp ha) ((mem_elements _).mp hb))

def scale (z : ℂ) (m : Mat ℂ) : Mat ℂ := ⟨z*m.a, z*m.b, z*m.c, z*m.d⟩

def twistedD (a : Element) : Mat ℂ := scale (chi a.2) (D a.1)

def liftedO (a : Element) : Mat ℂ := O a.1

theorem maps_one :
    twistedD (one3,0) = idMat ∧ liftedO (one3,0) = idMat := by
  simp [twistedD, liftedO, chi_zero, ComplexPair.maps_one, scale, idMat]

theorem twistedD_mul {a b : Element} (ha : a ∈ elements) (hb : b ∈ elements) :
    twistedD (product a b) = mul (twistedD a) (twistedD b) := by
  simp only [twistedD, product, chi_add, D_mul _ _ ((mem_elements _).mp ha) ((mem_elements _).mp hb),
    mul, scale, Mat.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem liftedO_mul {a b : Element} (ha : a ∈ elements) (hb : b ∈ elements) :
    liftedO (product a b) = mul (liftedO a) (liftedO b) :=
  O_mul _ _ ((mem_elements _).mp ha) ((mem_elements _).mp hb)

theorem relative_determinant (a : Element) (ha : a ∈ elements) :
    det (twistedD a) = chi a.2 ^ 2 * det (liftedO a) := by
  obtain ⟨hd,ho⟩ := determinants a.1 ((mem_elements _).mp ha)
  rw [liftedO, ho, ← hd]
  simp only [det, twistedD, scale]
  ring

theorem equal_determinants_iff (a : Element) (ha : a ∈ elements) :
    det (twistedD a) = det (liftedO a) ↔ a.2 = 0 ∨ a.2 = 4 := by
  have hn : det (liftedO a) ≠ 0 := by
    rw [liftedO, (determinants a.1 ((mem_elements _).mp ha)).2]
    unfold sign
    split <;> norm_num
  rw [relative_determinant a ha, ← chi_sq_one]
  exact ⟨fun h => mul_right_cancel₀ hn (h.trans (one_mul _).symm), fun h => by rw [h, one_mul]⟩

theorem trace_twist (a : Element) : tr (twistedD a) = chi a.2 * tr (D a.1) := by
  simp [twistedD, tr, scale, mul_add]

/-! ### The three possible comparisons -/

def opposite (g : Mat ℕ) : Bool := decide (trO4 g = ⟨-4 * trD g,0⟩)

def bothZero (g : Mat ℕ) : Bool := decide (trD g = 0 ∧ trO4 g = ⟨0,0⟩)

theorem opposite_iff (g : Mat ℕ) : -tr (D g) = tr (O g) ↔ opposite g = true := by
  rw [tr_D, tr_O, opposite, decide_eq_true_eq, eq_div_iff (by norm_num)]
  have he : -(trD g : ℂ) * 4 = embed ⟨-4 * trD g, 0⟩ := by simp [embed]; ring
  rw [he, embed_injective.eq_iff]
  exact eq_comm

private theorem O_zero (g : Mat ℕ) : tr (O g) = 0 ↔ trO4 g = ⟨0,0⟩ := by
  rw [tr_O, div_eq_iff (by norm_num), zero_mul]
  have e : embed ⟨0,0⟩ = 0 := by simp [embed]
  rw [← e, embed_injective.eq_iff]

theorem bothZero_iff (g : Mat ℕ) :
    tr (D g) = 0 ∧ tr (O g) = 0 ↔ bothZero g = true := by
  rw [tr_D, O_zero, bothZero, decide_eq_true_eq, Int.cast_eq_zero]

/-- At every group element the two nonzero traces agree up to sign. -/
theorem signed_traces (g : Mat ℕ) (hg : g ∈ gl) :
    tr (D g) = 0 ∨ tr (O g) = 0 ∨ tr (D g) = tr (O g) ∨ -tr (D g) = tr (O g) := by
  rw [O_zero, trace_agreement, opposite_iff, tr_D, Int.cast_eq_zero]
  have H : gl.all (fun a => decide (trD a = 0 ∨ trO4 a = ⟨0,0⟩ ∨
      agree a = true ∨ opposite a = true)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H g hg)

theorem other_slices (g : Mat ℕ) (hg : g ∈ gl) (j : Fin 8) (h0 : j ≠ 0) (h4 : j ≠ 4) :
    chi j * tr (D g) = tr (O g) ↔ bothZero g = true := by
  rw [← bothZero_iff]
  constructor
  · intro h
    have hz : tr (D g) = 0 := by
      by_contra hn
      rcases signed_traces g hg with hd | ho | hp | hm
      · exact hn hd
      · exact (mul_ne_zero (chi_ne_zero j) hn) (h.trans ho)
      · have hu : chi j = 1 := mul_right_cancel₀ hn (by rw [h, one_mul, hp])
        exact h0 ((chi_eq_one j).mp hu)
      · have hu : chi j = -1 := mul_right_cancel₀ hn (by rw [h, neg_one_mul, hm])
        exact ((chi_sq_one j).mp (by norm_num [hu])).elim h0 h4
    exact ⟨hz, by rw [← h, hz, mul_zero]⟩
  · rintro ⟨hd,ho⟩
    rw [hd, ho, mul_zero]

def traceMatch (a : Element) : Bool :=
  if a.2 = 0 then agree a.1 else if a.2 = 4 then opposite a.1 else bothZero a.1

theorem traceMatch_iff (a : Element) (ha : a ∈ elements) :
    tr (twistedD a) = tr (liftedO a) ↔ traceMatch a = true := by
  rw [trace_twist, liftedO, traceMatch]
  split
  · rename_i h
    rw [h, chi_zero, one_mul, trace_agreement]
  · rename_i h0
    split
    · rename_i h
      rw [h, chi_four, neg_one_mul, opposite_iff]
    · rename_i h4
      exact other_slices _ ((mem_elements _).mp ha) _ h0 h4

theorem slice_counts :
    gl.countP agree = 21 ∧ gl.countP opposite = 21 ∧ gl.countP bothZero = 12 := by
  decide +kernel

def count (P : Element → Prop) : ℕ := by
  classical
  exact elements.countP (fun a => decide (P a))

theorem disagreement_count :
    count (fun a => tr (twistedD a) ≠ tr (liftedO a)) = 270 := by
  unfold count
  have H : elements.countP (fun a => !traceMatch a) = 270 := by decide +kernel
  rw [← H]
  apply List.countP_congr
  intro a ha
  simp [Ne, traceMatch_iff a ha]

def fraction (P : Element → Prop) : ℚ := (count P : ℚ) / elements.length

theorem trace_disagreement :
    fraction (fun a => tr (twistedD a) ≠ tr (liftedO a)) = 45 / 64 := by
  rw [fraction, disagreement_count, elements_length]
  norm_num


/-! ### Restricting to the original group at cyclic coordinate zero -/

theorem at_zero (g : Mat ℕ) : twistedD (g,0) = D g ∧ liftedO (g,0) = O g := by
  simp [twistedD, liftedO, chi_zero, scale]

def NoInvariantLine (ρ : Element → Mat ℂ) : Prop :=
  ∀ v : ℂ × ℂ, (∀ a ∈ elements, ∃ z : ℂ, act (ρ a) v = z • v) → v = 0

theorem no_invariant_lines : NoInvariantLine twistedD ∧ NoInvariantLine liftedO := by
  constructor
  · intro v hv
    apply D_no_invariant_line v
    intro g hg
    rw [← (at_zero g).1]
    exact hv _ ((mem_elements _).mpr hg)
  · intro v hv
    apply O_no_invariant_line v
    intro g hg
    exact hv (g,0) ((mem_elements _).mpr hg)

theorem no_trace_twist :
    ¬ ∃ ψ : Element → ℂ, ∀ a ∈ elements, tr (liftedO a) = ψ a * tr (twistedD a) := by
  rintro ⟨ψ,h⟩
  apply ComplexPair.no_trace_twist
  refine ⟨fun g => ψ (g,0), ?_⟩
  intro g hg
  rw [← (at_zero g).1, ← (at_zero g).2]
  exact h _ ((mem_elements _).mpr hg)

end TraceComparison.Twist
