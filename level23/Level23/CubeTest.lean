module
public import Level23.Cardano
public import Level23.Examples
@[expose] public section
namespace Level23

section
variable {K : Type*} [Field K] {a b c : K}

/-- Multiplication of a cube root by c s, where s² = -3. -/
theorem PairCube.turn (h : PairCube a b) (c : K) :
    PairCube (9*c^3*b) (-3*c^3*a) := by
  obtain ⟨u,v,hu,hv⟩ := h
  refine ⟨-3*c*v,c*u,?_,?_⟩
  · linear_combination 9*c^3*hv
  · linear_combination -3*c^3*hu

theorem turn_iff (hc : c ≠ 0) (h3 : (3:K) ≠ 0) :
    PairCube a b ↔ PairCube (9*c^3*b) (-3*c^3*a) := by
  refine ⟨fun h ↦ h.turn c,fun h ↦ ?_⟩
  have hh := h.turn (-1/(3*c))
  convert hh using 1 <;> field_simp <;> ring

/-- Eliminate denominators from Cardano's test at a representation
X²+23Y² = 0 in the residue field. -/
theorem homogeneous {X Y : K} (h : X^2+23*Y^2=0) (hy : Y ≠ 0)
    (h23 : (23:K) ≠ 0) (h6 : (6:K) ≠ 0) :
    (∃ x : K, x^3-x-1=0) ↔ PairCube (-4*X*Y^2) (12*Y^3) := by
  have h3 : (3:K) ≠ 0 := by
    intro he
    exact h6 (by linear_combination 2*he)
  have hd : (X/Y)^2 = -23 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hy)]
    linear_combination h
  have hn : X/Y ≠ 0 := by
    intro he
    simp [he,h23] at hd
  rw [cardano hd hn h6, turn_iff (a := -4*X*Y^2) (inv_ne_zero hy) h3]
  field_simp
  ring
end

section
variable {p : ℕ} [hp : Fact p.Prime]

def Test (p : ℕ) [Fact p.Prime] (X Y : ℤ) : Prop :=
  PairCube (-4*(X : ZMod p)*Y^2) (12*(Y : ZMod p)^3)

theorem form_test (h6 : (6:ZMod p) ≠ 0) (h23 : (23:ZMod p) ≠ 0)
    (a c x y : ℤ) (hac : a*c=6) (hr : a*x^2+x*y+c*y^2 = (p:ℤ)) :
    HasRoot p ↔ Test p (2*a*x+y) y := by
  have hc := congrArg (fun t : ℤ ↦ (t : ZMod p)) hac
  norm_num at hc
  have ha : (a : ZMod p) ≠ 0 := left_ne_zero_of_mul (hc.symm ▸ h6)
  have hz := congrArg (fun t : ℤ ↦ (t : ZMod p)) hr
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self] at hz
  have hy : (y : ZMod p) ≠ 0 := by
    intro hy
    have hx : (x : ZMod p) = 0 := by simpa [hy,ha] using hz
    obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
    have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hdv : (p:ℤ) ∣ 1 := by
      use a*u^2 + u*v + c*v^2
      apply mul_left_cancel₀ hn
      rw [hu,hv] at hr
      linear_combination -hr
    exact hp.out.not_dvd_one (by exact_mod_cast hdv)
  unfold Test HasRoot
  apply homogeneous _ hy h23 h6
  push_cast
  linear_combination 4*(a:ZMod p)*hz - 4*(y:ZMod p)^2*hc

end
end Level23
