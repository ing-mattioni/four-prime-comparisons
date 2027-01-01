module
public import Level23.CellShift

/-! The two conventions for the completed function. Weight k shifts
the Gamma factors by k/2. Keeping Q^(s/2) rather than shifting it too
multiplies the result by Q^(k/4), also after meromorphic continuation. -/
@[expose] public section
open Complex Topology Filter Level23.Reciprocity Level23.Cell
namespace Level23.LineB.Rank127
noncomputable section

def gamma (a b : ℕ) (s : ℂ) := Gammaℝ s ^ a * Gammaℝ (s+1) ^ b

def scale (Q : ℝ) (a b : ℕ) (s : ℂ) := (Q : ℂ)^(s/2) * gamma a b s

def adjust (Q : ℝ) (k : ℤ) := (Q : ℂ)^((k : ℂ)/4)

theorem conductor_power {Q : ℝ} (hQ : 0 < Q) (k : ℤ) (a b : ℕ) (s : ℂ) :
    (Q : ℂ)^(s/2) * gamma a b (s - (k : ℂ)/2) =
      adjust Q k * scale Q a b (s - (k : ℂ)/2) := by
  rw [adjust,scale,← mul_assoc,← cpow_add _ _ (ofReal_ne_zero.mpr hQ.ne')]
  congr 2
  ring

theorem normal_const_mul {f : ℂ → ℂ} (h : Meromorphic f) (z s : ℂ) :
    normal (fun w => z * f w) s = z * normal f s := by
  have hm : Meromorphic (fun w => z * f w) := by fun_prop
  have h₁ := meromorphicNFOn_toMeromorphicNFOn (fun w => z * f w) Set.univ (Set.mem_univ s)
  have h₂ : MeromorphicNFAt (z • normal f) s :=
    (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ s)).smul_const
  have he : normal (fun w => z * f w) =ᶠ[𝓝[≠] s] z • normal f := by
    filter_upwards [normal_germ hm s,normal_germ h s] with y hy hy'
    change _ = z * normal f y
    rw [hy,hy']
  exact ((h₁.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds h₂).mp he).eq_of_nhds

variable {Q : ℝ} {a b j : ℕ} {D : Factors}

/-- Ordinary Euler data, with unshifted conductor power Q^(s/2). -/
def full (D : Factors) (Q : ℝ) (a b j : ℕ) : Factors where
  poly := (tate D j).poly
  scale s := (Q : ℂ)^(s/2) * gamma a b (s - j)

theorem change_completion (hQ : 0 < Q) (hD : D.scale = scale Q a b)
    {f Λ : ℂ → ℂ} (h : Continuation j (tate D j) f Λ) :
    Continuation j (full D Q a b j) f (fun w => adjust Q (weight j) * Λ w) := by
  refine ⟨h.ordinary,?_,h.finite,?_⟩
  · have := h.completed
    fun_prop
  intro s hs
  have e := conductor_power hQ (weight j) a b s
  rw [half] at e
  rw [h.infinity s hs,← mul_assoc]
  simp only [full,tate,hD,e]

/-- Every independently continued pair is identified at all complex
arguments, including poles in meromorphic normal form. -/
theorem full_shift (hQ : 0 < Q) (hD : D.scale = scale Q a b) (h : D.Valid) (j : ℕ) :
    (∃ f Λ, Continuation j (full D Q a b j) f Λ) ∧
    ∀ f Λ, Continuation j (full D Q a b j) f Λ → ∀ s : ℂ,
      normal f s = D.ordinary h (s - (weight j : ℂ)/2) ∧
      normal Λ s = adjust Q (weight j) * D.completed h (s - (weight j : ℂ)/2) := by
  obtain ⟨⟨g,G,hg⟩,he⟩ := exact_shift h j
  have hh := change_completion hQ hD hg
  refine ⟨⟨_,_,hh⟩,?_⟩
  intro f Λ hf s
  obtain ⟨ho,hc⟩ := Cell.unique hf hh
  rw [ho,hc,normal_const_mul hg.completed,(he g G hg s).1,(he g G hg s).2]
  exact ⟨rfl,rfl⟩

end
end Level23.LineB.Rank127
