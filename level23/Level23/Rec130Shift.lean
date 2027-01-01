module
public import Level23.CellShift

/-! Shift of an Euler datum and both analytic continuations for all
integral weights. This includes half-integral shifts for odd weights. -/

@[expose] public section
open Complex Polynomial Level23.Reciprocity
namespace Level23.LineB.Baez
noncomputable section

def center (w : ℤ) := (w : ℂ)/2
def radius (w : ℤ) (p : Nat.Primes) : ℂ := (p.val : ℂ) ^ center w

def shift (w : ℤ) (D : Factors) : Factors where
  poly p := (D.poly p).comp (C (radius w p) * X)
  scale s := D.scale (s - center w)

theorem shift_tate (j : ℕ) (D : Factors) : shift (Cell.weight j) D = Cell.tate D j := by
  simp only [shift,Cell.tate,radius,center,Cell.half,Complex.cpow_natCast]

theorem local_shift (w : ℤ) (D : Factors) (s : ℂ) (p : Nat.Primes) :
    (shift w D).localValue s p = D.localValue (s - center w) p := by
  have hn : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  simp only [Factors.localValue,shift,eval_comp,eval_mul,eval_C,eval_X,radius,
    ← Complex.cpow_add _ _ hn]
  rw [neg_sub,sub_eq_add_neg]

structure Continues (w : ℤ) (B : Factors) (f Λ : ℂ → ℂ) : Prop where
  ordinary : Meromorphic f
  completed : Meromorphic Λ
  finite : ∀ s : ℂ, (w : ℝ)/2 + 1 < s.re → HasProd (B.localValue s) (f s)
  infinity : ∀ s : ℂ, (w : ℝ)/2 + 1 < s.re → Λ s = B.scale s * f s

variable {B D : Factors} {f Λ g G : ℂ → ℂ} {w : ℤ}

theorem translate (w : ℤ) (h : D.Continues f Λ) :
    Continues w (shift w D) (fun s => f (s - center w)) (fun s => Λ (s - center w)) := by
  have hreg (s : ℂ) (hs : (w : ℝ)/2 + 1 < s.re) : 1 < (s - center w).re := by
    simp only [center,sub_re,div_ofNat_re,intCast_re]; linarith
  refine ⟨by simpa using h.ordinary,by simpa using h.completed,?_,
    fun s hs => h.completion _ (hreg s hs)⟩
  intro s hs
  rw [show (shift w D).localValue s = _ from funext (local_shift w D s)]
  exact h.product _ (hreg s hs)

theorem unique (h : Continues w B f Λ) (h' : Continues w B g G) :
    normal f = normal g ∧ normal Λ = normal G := by
  have he (s : ℂ) (hs : (w : ℝ)/2 + 1 < s.re) : f s = g s :=
    (h.finite s hs).unique (h'.finite s hs)
  refine ⟨normal_unique h.ordinary h'.ordinary he,
    normal_unique h.completed h'.completed (b := (w : ℝ)/2 + 1) fun s hs => ?_⟩
  rw [h.infinity s hs,h'.infinity s hs,he s hs]

def Compared (w : ℤ) (B D : Factors) (h : D.Valid) : Prop :=
  (∃ f Λ, Continues w B f Λ) ∧
  ∀ f Λ, Continues w B f Λ → ∀ s : ℂ,
    normal f s = D.ordinary h (s - center w) ∧ normal Λ s = D.completed h (s - center w)

theorem analytic (h : D.Valid) (he : B = shift w D) : Compared w B D h := by
  subst B
  have hc := h.choose_spec.choose_spec
  have ht := translate w hc
  refine ⟨⟨_,_,ht⟩,?_⟩
  intro f Λ hf s
  obtain ⟨ha,hb⟩ := unique hf ht
  rw [ha,hb,normal_translate hc.ordinary,normal_translate hc.completed]
  exact ⟨rfl,rfl⟩

end
end Level23.LineB.Baez
