module
public import Level23.HZeroShift
public import Level23.SplTheorem

/-! A Tate factor of weight 2j. Use arithmetic Frobenius on the covariant
model. Completion is normalized at the unitary variable, so conductor
and archimedean factors are translated together. -/
@[expose] public section
open Complex Polynomial Filter Topology
open Level23.Reciprocity
namespace Level23.Cell
noncomputable section

def weight (j : ℕ) : ℤ := 2 * (j : ℤ)

theorem half (j : ℕ) : (weight j : ℂ) / 2 = j := by simp [weight]

def tate (D : Factors) (j : ℕ) : Factors where
  poly p := (D.poly p).comp (C ((p.val : ℂ)^j) * X)
  scale s := D.scale (s - j)

theorem argument (p : Nat.Primes) (j : ℕ) (s : ℂ) :
    (p.val : ℂ)^j * (p.val : ℂ)^(-s) = (p.val : ℂ)^(-(s-j)) := by
  rw [← cpow_natCast,← cpow_add _ _ (by exact_mod_cast p.property.ne_zero)]
  congr 1
  ring

theorem local_shift (D : Factors) (j : ℕ) (s : ℂ) (p : Nat.Primes) :
    (tate D j).localValue s p = D.localValue (s - j) p := by
  simp only [Factors.localValue,tate,eval_comp,eval_mul,eval_C,eval_X,argument]

theorem shifts_add (D : Factors) (i j : ℕ) :
    tate (tate D i) j = tate D (i+j) := by
  unfold tate
  congr 1
  · funext p
    rw [comp_assoc,mul_comp,C_comp,X_comp,pow_add,map_mul,mul_assoc]
  · funext s
    dsimp only
    rw [Nat.cast_add,sub_sub,add_comm (j : ℂ)]

structure Continuation (j : ℕ) (D : Factors) (f Λ : ℂ → ℂ) : Prop where
  ordinary : Meromorphic f
  completed : Meromorphic Λ
  finite : ∀ s : ℂ, j + 1 < s.re → HasProd (D.localValue s) (f s)
  infinity : ∀ s : ℂ, j + 1 < s.re → Λ s = D.scale s * f s

theorem in_region {s : ℂ} {j : ℕ} (h : j + 1 < s.re) : 1 < (s - j).re := by
  rw [sub_re,natCast_re]
  linarith

theorem translate {D : Factors} {f Λ : ℂ → ℂ} (h : D.Continues f Λ) (j : ℕ) :
    Continuation j (tate D j) (fun s => f (s - j)) (fun s => Λ (s - j)) := by
  refine ⟨by simpa using h.ordinary,by simpa using h.completed,?_,
    fun _ hs => h.completion _ (in_region hs)⟩
  intro s hs
  rw [show (tate D j).localValue s = _ from funext (local_shift D j s)]
  exact h.product _ (in_region hs)

theorem unique {j : ℕ} {D : Factors} {f Λ g G : ℂ → ℂ}
    (h : Continuation j D f Λ) (k : Continuation j D g G) :
    normal f = normal g ∧ normal Λ = normal G := by
  have he (s : ℂ) (hs : j + 1 < s.re) : f s = g s :=
    (h.finite s hs).unique (k.finite s hs)
  refine ⟨normal_unique h.ordinary k.ordinary he,
    normal_unique h.completed k.completed (b := j + 1) fun s hs => ?_⟩
  rw [h.infinity s hs,k.infinity s hs,he s hs]

theorem exact_shift {D : Factors} (h : D.Valid) (j : ℕ) :
    (∃ f Λ, Continuation j (tate D j) f Λ) ∧
    ∀ f Λ, Continuation j (tate D j) f Λ → ∀ s : ℂ,
      normal f s = D.ordinary h (s - (weight j : ℂ)/2) ∧
      normal Λ s = D.completed h (s - (weight j : ℂ)/2) := by
  have hc := h.choose_spec.choose_spec
  have ht := translate hc j
  refine ⟨⟨_,_,ht⟩,?_⟩
  intro f Λ h' s
  obtain ⟨ho,hl⟩ := unique h' ht
  rw [ho,hl,LineB.normal_translate hc.ordinary,LineB.normal_translate hc.completed,half]
  exact ⟨rfl,rfl⟩

end
end Level23.Cell
