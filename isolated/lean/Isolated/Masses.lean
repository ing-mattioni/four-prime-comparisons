import Isolated.Rank

/-!
# Local sign rigidity and the diagonal measure

A point of Ω can stand for a good prime power. Only the displayed moments and
linearity of the means are used here. On an infinite set one can extend the
means algebraically from the span of the tests in question. No positivity or
summability on the space of *all* functions is required.

The global input to sign rigidity is the separation implication for the two
tensor constituents. It is not a consequence of an arbitrary family of means.
-/

noncomputable section

open Filter Polynomial
open scoped Topology

namespace Isolated.Masses

variable {Ω ι : Type*} {F : Filter ι} {M : ι → (Ω → ℝ) →ₗ[ℝ] ℝ}
  {t y x z : Ω → ℝ} {a b : ℝ}

/-- The two normalized tensor traces differ by this amount. -/
def gap (x z : ℝ) : ℝ := x*(z^2-1) - z*(x^2-1)

/-- The only possible residual difference is the sign ambiguity at t = y = 2.
Its square is detected by subtracting two low-moment tests. -/
theorem gap_sq (x z : ℝ) (cube : x*(x^2-2) = z*(z^2-2))
    (fourth : x^4-3*x^2+1 = z^4-3*z^2+1) :
    gap x z ^ 2 = (x-z)^2 - (x^2-z^2)^2 := by
  by_cases hx : x = z
  · simp [gap, hx]
  have h : x^2+x*z+z^2-2 = 0 := by
    apply (mul_eq_zero.mp (show (x-z)*(x^2+x*z+z^2-2) = 0 by
      linear_combination cube)).resolve_left (sub_ne_zero.mpr hx)
  have f : (x+z)*(x^2+z^2-3) = 0 := by
    apply (mul_eq_zero.mp (show (x-z)*((x+z)*(x^2+z^2-3)) = 0 by
      linear_combination fourth)).resolve_left (sub_ne_zero.mpr hx)
  have g : gap x z = (z-x)*(x*z+1) := by unfold gap; ring
  rw [g]
  rcases mul_eq_zero.mp f with hz | hs
  · have zz : z = -x := by linarith
    rw [zz] at h ⊢
    have h2 : x^2 = 2 := by linear_combination h
    linear_combination 4*x^4*h2
  · have hp : x*z+1 = 0 := by linear_combination h - hs
    rw [hp]
    linear_combination (x-z)^2 * (hs + 2 * hp)

/-- Truncated second moments of the two squared traces. -/
structure Second (F : Filter ι) (M : ι → (Ω → ℝ) →ₗ[ℝ] ℝ) (t y : Ω → ℝ) : Prop where
  left : Tendsto (fun s => M s t) F (𝓝 1)
  right : Tendsto (fun s => M s y) F (𝓝 1)
  left_sq : Tendsto (fun s => M s (t^2)) F (𝓝 2)
  right_sq : Tendsto (fun s => M s (y^2)) F (𝓝 2)
  cross : Tendsto (fun s => M s (t*y)) F (𝓝 1)

theorem Second.difference (h : Second F M t y) :
    Tendsto (fun s => M s ((t-y)^2)) F (𝓝 2) := by
  have eq : (t-y)^2 = t^2 + y^2 - (2:ℝ) • (t*y) := by
    funext w
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [eq]
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  have lm := (h.left_sq.add h.right_sq).sub (h.cross.const_mul (2:ℝ))
  norm_num at lm
  exact lm

/-- An abstract Rankin–Selberg separation input turns vanishing mean square
into equality of the two candidate tensor traces at every good point. -/
theorem sign (cube : ∀ w, x w*((x w)^2-2) = z w*((z w)^2-2))
    (fourth : ∀ w, (x w)^4-3*(x w)^2+1 = (z w)^4-3*(z w)^2+1)
    (low : Second F M (x^2) (z^2))
    (dist : Tendsto (fun s => M s ((x-z)^2)) F (𝓝 2))
    (sep : Tendsto (fun s => M s (fun w => gap (x w) (z w) ^ 2)) F (𝓝 0) →
      ∀ w, gap (x w) (z w) = 0) :
    ∀ w, x w = z w ∨ (x w*z w = -1 ∧ (x w)^2 + (z w)^2 = 3) := by
  have eq : (fun w => gap (x w) (z w) ^ 2) = (x-z)^2 - (x^2-z^2)^2 := by
    funext w
    exact gap_sq _ _ (cube w) (fourth w)
  have lm := dist.sub low.difference
  rw [sub_self] at lm
  have hz := sep (by simp only [eq, map_sub]; exact lm)
  intro w
  by_cases h : x w = z w
  · exact .inl h
  have hp : x w*z w+1 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr h)
    have hw := hz w
    unfold gap at hw
    linear_combination -hw
  have hs : (x w)^2+x w*z w+(z w)^2-2 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr h)
    linear_combination cube w
  exact .inr ⟨by linarith, by linarith⟩

/-- Ordered off-diagonal atom. -/
def atom (t y : Ω → ℝ) (a b : ℝ) (w : Ω) : ℝ :=
  if t w = a ∧ y w = b then 1 else 0

def Supported (t y : Ω → ℝ) (a b : ℝ) : Prop :=
  ∀ w, t w = y w ∨ (t w = a ∧ y w = b) ∨ (t w = b ∧ y w = a)

theorem supported_of_sign (hs : a+b = 3) (hp : a*b = 1)
    (h : ∀ w, x w = z w ∨ (x w*z w = -1 ∧ (x w)^2 + (z w)^2 = 3)) :
    Supported (x^2) (z^2) a b := by
  intro w
  simp only [Pi.pow_apply]
  rcases h w with he | ⟨h1,h2⟩
  · exact .inl (by rw [he])
  have root : ((x w)^2-a)*((x w)^2-b) = 0 := by
    linear_combination (x w)^2 * (h2 - hs) + hp - (x w*z w-1) * h1
  rcases mul_eq_zero.mp root with ha | hb
  · exact .inr (.inl ⟨sub_eq_zero.mp ha, by linarith⟩)
  · exact .inr (.inr ⟨sub_eq_zero.mp hb, by linarith⟩)

theorem mass (h : Second F M t y) (hs : a+b = 3) (hp : a*b = 1)
    (supp : Supported t y a b) :
    Tendsto (fun s => M s (atom t y a b)) F (𝓝 (1/5)) := by
  have h5 : (a-b)^2 = 5 := by linear_combination (a+b+3)*hs - 4*hp
  have hn : a ≠ b := by
    intro eq
    rw [eq, sub_self] at h5
    norm_num at h5
  have eq : atom t y a b = (1/10:ℝ) • ((t-y)^2 + (a-b) • (t-y)) := by
    funext w
    simp only [atom, Pi.smul_apply, Pi.add_apply, Pi.pow_apply, Pi.sub_apply, smul_eq_mul]
    rcases supp w with he | ⟨ha,hb⟩ | ⟨hb,ha⟩
    · rw [if_neg (fun hw => hn (hw.1.symm.trans (he.trans hw.2))), he]
      ring
    · rw [if_pos ⟨ha,hb⟩, ha, hb]
      linear_combination -1/5*h5
    · rw [if_neg (fun hw => hn (hw.1.symm.trans hb)), hb, ha]
      ring
  rw [eq]
  simp only [map_smul, map_add, map_sub, smul_eq_mul]
  have lm := (h.difference.add ((h.left.sub h.right).const_mul (a-b))).const_mul (1/10:ℝ)
  norm_num at lm
  exact lm

/-- The diagonal part of the mean, applied to a polynomial in t. -/
def diagonal (M : ι → (Ω → ℝ) →ₗ[ℝ] ℝ) (t y : Ω → ℝ) (s : ι) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := M s (fun w => if t w = y w then f.eval (t w) else 0)
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext w
    simp only [Pi.add_apply, eval_add]
    split <;> simp
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext w
    simp only [Pi.smul_apply, eval_smul]
    split <;> simp

/-- Subtract the contributions of both off-diagonal atoms. -/
theorem remove (h : Second F M t y) (hs : a+b = 3) (hp : a*b = 1)
    (supp : Supported t y a b) (j : ℕ) {v : ℝ}
    (glob : Tendsto (fun s => M s (t^j)) F (𝓝 v)) :
    Tendsto (fun s => diagonal M t y s (X^j)) F (𝓝 (v - (a^j+b^j)/5)) := by
  have hn : a ≠ b := by
    intro eq
    rw [eq] at hs hp
    nlinarith
  have fst := mass h hs hp supp
  have snd := mass h (show b+a = 3 by linarith) (show b*a = 1 by rw [mul_comm, hp])
    (t := t) (y := y) (fun w => (supp w).imp_right Or.symm)
  have eq : (fun w => if t w = y w then (X^j : ℝ[X]).eval (t w) else 0) =
      t^j - (a^j • atom t y a b + b^j • atom t y b a) := by
    funext w
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, eval_pow, eval_X, atom]
    rcases supp w with he | ⟨ha,hb⟩ | ⟨hb,ha⟩
    · have h1 : ¬(t w = a ∧ y w = b) := fun hw => hn (hw.1.symm.trans (he.trans hw.2))
      have h2 : ¬(t w = b ∧ y w = a) := fun hw => hn.symm (hw.1.symm.trans (he.trans hw.2))
      rw [if_pos he, if_neg h1, if_neg h2]
      ring
    · simp [ha, hb, hn]
    · simp [ha, hb, hn.symm]
  change Tendsto (fun s => M s (fun w => if t w = y w then (X^j : ℝ[X]).eval (t w) else 0)) _ _
  rw [eq, show (a^j+b^j)/5 = a^j*(1/5)+b^j*(1/5) by ring]
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  exact glob.sub ((fst.const_mul _).add (snd.const_mul _))

/-- The extra three limits are the mass, third and fourth moments of t. -/
structure Low (F : Filter ι) (M : ι → (Ω → ℝ) →ₗ[ℝ] ℝ) (t y : Ω → ℝ) : Prop
    extends Second F M t y where
  constant : Tendsto (fun s => M s 1) F (𝓝 1)
  third : Tendsto (fun s => M s (t^3)) F (𝓝 5)
  fourth : Tendsto (fun s => M s (t^4)) F (𝓝 14)

/-- The off-diagonal law and all degree-four diagonal moments follow from
the global moments and the trace support, without any higher-moment inputs. -/
theorem law (h : Low F M t y) (hs : a+b = 3) (hp : a*b = 1)
    (supp : Supported t y a b) :
    Tendsto (fun s => M s (atom t y a b)) F (𝓝 (1/5)) ∧
    Tendsto (fun s => M s (atom t y b a)) F (𝓝 (1/5)) ∧
    Rank.Moments F (diagonal M t y) 4 := by
  refine ⟨mass h.toSecond hs hp supp,
    mass h.toSecond (by rw [add_comm, hs]) (by rw [mul_comm, hp])
      (fun w => (supp w).imp_right Or.symm), ?_⟩
  have h2 : a^2+b^2 = 7 := by linear_combination (a+b+3)*hs - 2*hp
  have h3 : a^3+b^3 = 18 := by
    linear_combination ((a+b)^2+3*(a+b)+6)*hs - 3*(a+b)*hp
  have h4 : a^4+b^4 = 47 := by
    linear_combination (a^2+b^2+7)*h2 - 2*(a*b+1)*hp
  apply Rank.of_five
  · have lm := remove h.toSecond hs hp supp 0 (v:=1) (by rw [pow_zero]; exact h.constant)
    norm_num at lm
    exact lm
  · have lm := remove h.toSecond hs hp supp 1 (v:=1) (by rw [pow_one]; exact h.left)
    norm_num [hs] at lm
    exact lm
  · have lm := remove h.toSecond hs hp supp 2 h.left_sq
    norm_num [h2] at lm
    exact lm
  · have lm := remove h.toSecond hs hp supp 3 h.third
    norm_num [h3] at lm
    exact lm
  · have lm := remove h.toSecond hs hp supp 4 h.fourth
    norm_num [h4] at lm
    exact lm

def high : ℝ := (3 + Real.sqrt 5)/2
def low : ℝ := (3 - Real.sqrt 5)/2

/-- Combine sign rigidity, atom recovery, quadrature and rank saturation.
The only positivity hypothesis is on the diagonal tests through degree K+2.
Here K is the largest half-index and e is the common parity. -/
theorem force [F.NeBot]
    (cube : ∀ w, x w*((x w)^2-2) = z w*((z w)^2-2))
    (fourth : ∀ w, (x w)^4-3*(x w)^2+1 = (z w)^4-3*(z w)^2+1)
    (initial : Low F M (x^2) (z^2))
    (dist : Tendsto (fun s => M s ((x-z)^2)) F (𝓝 2))
    (sep : Tendsto (fun s => M s (fun w => gap (x w) (z w) ^ 2)) F (𝓝 0) →
      ∀ w, gap (x w) (z w) = 0)
    {e K : ℕ} (he : e ≤ 1) {S : Finset ℕ} {d : ℕ → ℝ}
    (mem : K ∈ S) (hK : ∀ k ∈ S, k ≤ K) (hd : ∀ k ∈ S, 0 < d k)
    (pos : Rank.Positive (diagonal M (x^2) (z^2)) (K + 2))
    {r : ℝ} (lim : Tendsto (Rank.pairing e S d (diagonal M (x^2) (z^2))) F (𝓝 r))
    (bound : r ≤ Rank.total e S d) :
    (∀ w, x w = z w ∨ (x w*z w = -1 ∧ (x w)^2 + (z w)^2 = 3)) ∧
    Tendsto (fun s => M s (atom (x^2) (z^2) high low)) F (𝓝 (1/5)) ∧
    Tendsto (fun s => M s (atom (x^2) (z^2) low high)) F (𝓝 (1/5)) ∧
    r = Rank.total e S d ∧ Rank.Moments F (diagonal M (x^2) (z^2)) (K + 2) := by
  have hs : high + low = 3 := by unfold high low; ring
  have hp : high * low = 1 := by
    unfold high low
    linear_combination -1/4 * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have supp := sign cube fourth initial.toSecond dist sep
  obtain ⟨hl,hr,hm⟩ := law initial hs hp (supported_of_sign hs hp supp)
  exact ⟨supp, hl, hr, Rank.force he mem hK hd pos hm lim bound⟩

end Isolated.Masses
