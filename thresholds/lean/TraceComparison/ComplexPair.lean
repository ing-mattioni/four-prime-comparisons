import TraceComparison.Cubic
import TraceComparison.Projection
import Mathlib.Data.Real.Sqrt

/-!
# Complex realizations of the two finite representations

The integral calculation in `Cubic` stores four times the octahedral matrix.
Here we embed its coefficient ring in ℂ and remove that denominator. Agreement
and strict magnitude comparisons then transport to genuine complex traces.
All fractions below use counting measure on the finite group.
-/

noncomputable section
namespace TraceComparison.ComplexPair
open TraceComparison.Cubic

def root : ℂ := (Real.sqrt 2 : ℂ) * Complex.I

theorem root_sq : root ^ 2 = -2 := by
  rw [root, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.I_sq]
  norm_num

def embed (u : Quad) : ℂ := u.x + u.y * root

theorem embed_re (u : Quad) : (embed u).re = u.x := by
  simp [embed, root]

theorem embed_im (u : Quad) : (embed u).im = u.y * Real.sqrt 2 := by
  simp [embed, root]

theorem embed_injective : Function.Injective embed := by
  intro u v h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  rw [embed_re, embed_re] at hx
  rw [embed_im, embed_im] at hy
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  have hxy : u.x = v.x := by exact_mod_cast hx
  have hyy : u.y = v.y := by exact_mod_cast mul_right_cancel₀ hn hy
  cases u
  cases v
  exact Quad.mk.injEq _ _ _ _ |>.mpr ⟨hxy, hyy⟩

theorem embed_plus (u v : Quad) : embed (u.plus v) = embed u + embed v := by
  simp only [embed, Quad.plus, Int.cast_add]
  ring

theorem embed_scale (n : ℤ) (u : Quad) : embed (u.scale n) = n * embed u := by
  simp only [embed, Quad.scale, Int.cast_mul]
  ring

theorem embed_times (u v : Quad) : embed (u.times v) = embed u * embed v := by
  simp only [embed, Quad.times, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  symm
  calc
    _ = u.x * (v.x : ℂ) + (u.x * (v.y : ℂ) + u.y * (v.x : ℂ)) * root +
        u.y * (v.y : ℂ) * root ^ 2 := by ring
    _ = _ := by rw [root_sq]; ring

theorem embed_normSq (u : Quad) : Complex.normSq (embed u) = u.normSq := by
  rw [Complex.normSq_apply, embed_re, embed_im, mul_mul_mul_comm (u.y : ℝ),
    Real.mul_self_sqrt (by norm_num)]
  simp only [Quad.normSq, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

/-! ### The two complex matrix maps -/

def mul (g h : Mat ℂ) : Mat ℂ :=
  ⟨g.a * h.a + g.b * h.c, g.a * h.b + g.b * h.d,
   g.c * h.a + g.d * h.c, g.c * h.b + g.d * h.d⟩

def tr (g : Mat ℂ) : ℂ := g.a + g.d

def det (g : Mat ℂ) : ℂ := g.a * g.d - g.b * g.c

def idMat : Mat ℂ := ⟨1,0,0,1⟩

private def castD (g : Mat ℤ) : Mat ℂ := ⟨g.a, g.b, g.c, g.d⟩

private def divideO (g : Mat Quad) (n : ℂ) : Mat ℂ :=
  ⟨embed g.a / n, embed g.b / n, embed g.c / n, embed g.d / n⟩

def D (g : Mat ℕ) : Mat ℂ := castD (dihedral g)

def O (g : Mat ℕ) : Mat ℂ := divideO (oct4 g) 4

theorem maps_one : D one3 = idMat ∧ O one3 = idMat := by
  rw [D, O, identity_images.1, identity_images.2]
  norm_num [castD, divideO, embed, idMat]

theorem D_mul (g h : Mat ℕ) (hg : g ∈ gl) (hh : h ∈ gl) :
    D (mul3 g h) = mul (D g) (D h) := by
  unfold D
  rw [← dihedral_mul g h hg hh]
  simp [mul, castD, mulD]

theorem O_mul (g h : Mat ℕ) (hg : g ∈ gl) (hh : h ∈ gl) :
    O (mul3 g h) = mul (O g) (O h) := by
  symm
  calc
    _ = divideO (mulO (oct4 g) (oct4 h)) 16 := by
      simp only [O, mul, divideO, mulO, Mat.mk.injEq, embed_plus, embed_times]
      exact ⟨by ring, by ring, by ring, by ring⟩
    _ = _ := by
      rw [oct4_mul g h hg hh]
      simp only [O, divideO, scaleO, Mat.mk.injEq, embed_scale, Int.cast_ofNat]
      exact ⟨by ring, by ring, by ring, by ring⟩

theorem O_injective {g h : Mat ℕ} (hg : g ∈ gl) (hh : h ∈ gl) (e : O g = O h) :
    g = h := by
  apply oct4_injective hg hh
  have hn : (4 : ℂ) ≠ 0 := by norm_num
  have hi : Function.Injective (fun u => embed u / 4) :=
    fun _ _ he => embed_injective ((div_left_inj' hn).mp he)
  revert e
  unfold O
  generalize oct4 g = a
  generalize oct4 h = b
  cases a
  cases b
  simp only [divideO, Mat.mk.injEq]
  exact fun h => ⟨hi h.1, hi h.2.1, hi h.2.2.1, hi h.2.2.2⟩

theorem determinants (g : Mat ℕ) (hg : g ∈ gl) :
    det (D g) = (sign g : ℂ) ∧ det (O g) = (sign g : ℂ) := by
  obtain ⟨hd,ho⟩ := common_determinant g hg
  constructor
  · rw [← hd]
    simp [detD, det, D, castD]
  · calc
      _ = embed (detO (oct4 g)) / 16 := by
        simp only [det, O, divideO, detO, embed_plus, embed_scale, embed_times,
          Int.cast_neg, Int.cast_one]
        ring
      _ = _ := by rw [ho]; simp [embed]

/-! ### Complex traces and magnitudes -/

theorem tr_D (g : Mat ℕ) : tr (D g) = (trD g : ℂ) := by
  simp [tr, D, castD, trD]

theorem tr_O (g : Mat ℕ) : tr (O g) = embed (trO4 g) / 4 := by
  simp only [tr, O, divideO, trO4, embed_plus, add_div]

theorem trace_agreement (g : Mat ℕ) : tr (D g) = tr (O g) ↔ agree g = true := by
  rw [tr_D, tr_O, agree, decide_eq_true_eq, eq_div_iff (by norm_num)]
  have he : (trD g : ℂ) * 4 = embed ⟨4 * trD g, 0⟩ := by simp [embed]; ring
  rw [he, embed_injective.eq_iff]
  exact eq_comm

/-- Uniform probability on the 48 group elements. -/
def fraction (P : Mat ℕ → Prop) : ℚ := by
  classical
  exact (gl.countP (fun g => decide (P g)) : ℚ) / gl.length

private theorem fraction_eq (P : Mat ℕ → Prop) (b : Mat ℕ → Bool)
    (h : ∀ g, P g ↔ b g = true) : fraction P = (gl.countP b : ℚ) / gl.length := by
  classical
  unfold fraction
  have e : (fun g => decide (P g)) = b := by
    funext g
    simp [h g]
  rw [e]

theorem trace_disagreement : fraction (fun g => tr (D g) ≠ tr (O g)) = 9 / 16 := by
  rw [fraction_eq _ (fun g => !agree g) (by intro g; simp [trace_agreement, Ne])]
  rw [trace_counts.2, gl_length]
  norm_num

/-- Absolute value of a complex number, defined directly from the squared norm. -/
def magnitude (z : ℂ) : ℝ := Real.sqrt (Complex.normSq z)

theorem mag_D (g : Mat ℕ) : 16 * Complex.normSq (tr (D g)) = (magD16 g : ℝ) := by
  rw [tr_D, Complex.normSq_intCast]
  simp only [magD16, Int.cast_mul, Int.cast_ofNat]
  ring

theorem mag_O (g : Mat ℕ) : 16 * Complex.normSq (tr (O g)) = (magO16 g : ℝ) := by
  rw [tr_O, Complex.normSq_div, embed_normSq, Complex.normSq_ofNat]
  unfold magO16
  ring

theorem D_larger (g : Mat ℕ) :
    magnitude (tr (O g)) < magnitude (tr (D g)) ↔ magO16 g < magD16 g := by
  rw [magnitude, magnitude, Real.sqrt_lt_sqrt_iff (Complex.normSq_nonneg _),
    ← mul_lt_mul_iff_right₀ (show (0 : ℝ) < 16 by norm_num), mag_O, mag_D]
  exact_mod_cast Iff.rfl

theorem O_larger (g : Mat ℕ) :
    magnitude (tr (D g)) < magnitude (tr (O g)) ↔ magD16 g < magO16 g := by
  rw [magnitude, magnitude, Real.sqrt_lt_sqrt_iff (Complex.normSq_nonneg _),
    ← mul_lt_mul_iff_right₀ (show (0 : ℝ) < 16 by norm_num), mag_D, mag_O]
  exact_mod_cast Iff.rfl

theorem strict_magnitudes :
    fraction (fun g => magnitude (tr (O g)) < magnitude (tr (D g))) = 1 / 8 ∧
    fraction (fun g => magnitude (tr (D g)) < magnitude (tr (O g))) = 1 / 4 := by
  rw [fraction_eq _ (fun g => magD16 g > magO16 g) (by intro g; simp [D_larger]),
      fraction_eq _ (fun g => magD16 g < magO16 g) (by intro g; simp [O_larger])]
  rw [magnitude_counts.1, magnitude_counts.2.1, gl_length]
  norm_num

theorem magnitude_disagreement :
    fraction (fun g => magnitude (tr (D g)) ≠ magnitude (tr (O g))) = 3 / 8 := by
  have H (g : Mat ℕ) :
      magnitude (tr (D g)) ≠ magnitude (tr (O g)) ↔ (magD16 g != magO16 g) = true := by
    rw [bne_iff_ne, ne_iff_lt_or_gt, ne_iff_lt_or_gt, D_larger, O_larger]
  rw [fraction_eq _ _ H, magnitude_counts.2.2, gl_length]
  norm_num

/-! ### Irreducibility by excluding invariant lines

On a common invariant line the products AB and BA agree. We use a
transposition and a three-cycle in the quotient, and two quaternion units
for the faithful representation.
-/

def act (m : Mat ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (m.a * v.1 + m.b * v.2, m.c * v.1 + m.d * v.2)

private theorem act_mul (a b : Mat ℂ) (v : ℂ × ℂ) : act (mul a b) v = act a (act b v) := by
  simp only [act, mul, Prod.mk.injEq]
  constructor <;> ring

private theorem act_scale (a : Mat ℂ) (z : ℂ) (v : ℂ × ℂ) :
    act a (z • v) = z • act a v := by
  simp only [act, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- In dimension two every proper nonzero invariant subspace is a line. -/
def NoInvariantLine (ρ : Mat ℕ → Mat ℂ) : Prop :=
  ∀ v : ℂ × ℂ, (∀ g ∈ gl, ∃ z : ℂ, act (ρ g) v = z • v) → v = 0

private theorem commute_on_line {ρ : Mat ℕ → Mat ℂ}
    (hm : ∀ a b, a ∈ gl → b ∈ gl → ρ (mul3 a b) = mul (ρ a) (ρ b))
    {v : ℂ × ℂ} (hv : ∀ g ∈ gl, ∃ z : ℂ, act (ρ g) v = z • v)
    (a b : Mat ℕ) (ha : a ∈ gl) (hb : b ∈ gl) :
    act (ρ (mul3 a b)) v = act (ρ (mul3 b a)) v := by
  obtain ⟨x,hx⟩ := hv a ha
  obtain ⟨y,hy⟩ := hv b hb
  rw [hm a b ha hb, hm b a hb ha, act_mul, act_mul, hy, hx, act_scale, act_scale,
      hx, hy, smul_smul, smul_smul, mul_comm]

theorem D_no_invariant_line : NoInvariantLine D := by
  rintro ⟨x,y⟩ h
  let a : Mat ℕ := ⟨1,0,0,2⟩
  let b : Mat ℕ := ⟨1,1,0,1⟩
  have H := commute_on_line D_mul h a b (by decide +kernel) (by decide +kernel)
  have f : dihedral (mul3 a b) = ⟨-1,-1,0,1⟩ := by decide +kernel
  have g : dihedral (mul3 b a) = ⟨0,1,1,0⟩ := by decide +kernel
  norm_num [D, f, g, castD, act] at H
  obtain ⟨h₁,h₂⟩ := H
  subst y
  have hx : (3 : ℂ) * x = 0 := by
    calc
      _ = x - (-x + -x) := by ring
      _ = 0 := by rw [h₁, sub_self]
  have := (mul_eq_zero.mp hx).resolve_left (by norm_num)
  simp [this]

theorem O_no_invariant_line : NoInvariantLine O := by
  rintro ⟨x,y⟩ h
  let a : Mat ℕ := ⟨0,1,2,0⟩
  let b : Mat ℕ := ⟨1,1,1,2⟩
  have H := commute_on_line O_mul h a b (by decide +kernel) (by decide +kernel)
  have f : oct4 (mul3 a b) = ⟨⟨0,4⟩,⟨-4,0⟩,⟨-4,0⟩,⟨0,-4⟩⟩ := by decide +kernel
  have g : oct4 (mul3 b a) = ⟨⟨0,-4⟩,⟨4,0⟩,⟨4,0⟩,⟨0,4⟩⟩ := by decide +kernel
  norm_num [O, f, g, divideO, embed, act] at H
  obtain ⟨h₁,h₂⟩ := H
  have hxy : y = root * x := by
    have H₁ := sub_eq_zero.mpr h₁
    apply (mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num))
    ring_nf at H₁ ⊢
    grind
  rw [hxy] at h₂
  have hx : (2 : ℂ) * x = 0 := by
    have H₂ := sub_eq_zero.mpr h₂
    ring_nf at H₂
    rw [root_sq] at H₂
    grind
  have := (mul_eq_zero.mp hx).resolve_left (by norm_num)
  simp [hxy, this]

/-- A projective 4-cycle has zero dihedral trace and nonzero octahedral trace.
    Even an arbitrary scalar function cannot transform the former into the latter. -/
theorem no_trace_twist :
    ¬ ∃ χ : Mat ℕ → ℂ, ∀ g ∈ gl, tr (O g) = χ g * tr (D g) := by
  rintro ⟨χ,h⟩
  let g : Mat ℕ := ⟨0,1,1,1⟩
  have H := h g (by decide +kernel)
  have f : trD g = 0 := by decide +kernel
  have e : agree g = false := by decide +kernel
  have hd : tr (D g) = 0 := by rw [tr_D, f, Int.cast_zero]
  rw [hd, mul_zero] at H
  have ha := (trace_agreement g).mp (hd.trans H.symm)
  simp [e] at ha

/-- The reciprocal local factor det(1 − T M), as a polynomial function. -/
def eulerPolynomial (m : Mat ℂ) (t : ℂ) : ℂ := 1 - tr m * t + det m * t ^ 2

theorem euler_eq_iff (g : Mat ℕ) (hg : g ∈ gl) :
    eulerPolynomial (D g) = eulerPolynomial (O g) ↔ tr (D g) = tr (O g) := by
  obtain ⟨hd,ho⟩ := determinants g hg
  constructor
  · intro h
    have H := congrFun h 1
    simpa [eulerPolynomial, hd, ho] using H
  · intro h
    funext t
    rw [eulerPolynomial, eulerPolynomial, hd, ho, h]

theorem euler_disagreement :
    fraction (fun g => eulerPolynomial (D g) ≠ eulerPolynomial (O g)) = 9 / 16 := by
  classical
  rw [← trace_disagreement]
  unfold fraction
  congr 2
  apply List.countP_congr
  intro g hg
  simp [Ne, euler_eq_iff g hg]

end TraceComparison.ComplexPair
