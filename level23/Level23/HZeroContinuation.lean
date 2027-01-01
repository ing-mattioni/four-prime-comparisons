module
public import Mathlib

/-! Continuation of ordinary and completed Euler products. Each side
is specified on its own by the local data, without choosing values at
poles. We use Mathlib normal form for pointwise comparison on ℂ. -/

@[expose] public section
open Complex Filter Topology Polynomial
namespace Level23.Reciprocity
noncomputable section

def normal (f : ℂ → ℂ) := toMeromorphicNFOn f Set.univ

theorem normal_germ {f : ℂ → ℂ} (h : Meromorphic f) (s : ℂ) :
    normal f =ᶠ[𝓝[≠] s] f :=
  (meromorphicOn_univ.mpr h).toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ _)

theorem normal_entire {f : ℂ → ℂ} (h : Differentiable ℂ f) : normal f = f :=
  toMeromorphicNFOn_eq_self.mpr (analyticOnNhd_univ_iff_differentiable.mpr h).meromorphicNFOn

theorem identity {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    {b : ℝ} (he : ∀ s : ℂ, b < s.re → f s = g s) (s : ℂ) : f =ᶠ[𝓝[≠] s] g := by
  let a : ℂ := ↑(b+1)
  have ha : b < a.re := by simp [a]
  have hz : meromorphicOrderAt (f-g) a = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_re).mem_nhds ha :
      {z : ℂ | b < z.re} ∈ 𝓝 a)] with z hz
    exact sub_eq_zero.mpr (he z hz)
  have h := (meromorphicOn_univ.mpr (hf.sub hg)).meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ a) (Set.mem_univ s) hz
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp h] with z hz
  exact sub_eq_zero.mp hz

theorem normal_unique {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    {b : ℝ} (he : ∀ s : ℂ, b < s.re → f s = g s) : normal f = normal g := by
  funext s
  have hn := (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ s))
  have hm := (meromorphicNFOn_toMeromorphicNFOn g Set.univ (Set.mem_univ s))
  exact ((hn.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hm).mp
    ((normal_germ hf s).trans ((identity hf hg he s).trans (normal_germ hg s).symm))).eq_of_nhds

theorem entire_mero {f : ℂ → ℂ} (h : Differentiable ℂ f) : Meromorphic f :=
  meromorphicOn_univ.mp (analyticOnNhd_univ_iff_differentiable.mpr h).meromorphicOn

structure Factors where
  poly : Nat.Primes → ℂ[X]
  scale : ℂ → ℂ

namespace Factors
variable (D : Factors)

def localValue (s : ℂ) (p : Nat.Primes) : ℂ :=
  ((D.poly p).eval ((p.val : ℂ) ^ (-s)))⁻¹

structure Continues (f Λ : ℂ → ℂ) : Prop where
  ordinary : Meromorphic f
  completed : Meromorphic Λ
  product : ∀ s : ℂ, 1 < s.re → HasProd (D.localValue s) (f s)
  completion : ∀ s : ℂ, 1 < s.re → Λ s = D.scale s * f s

def Valid : Prop := ∃ f Λ, D.Continues f Λ

/-- Only defined for local data with a proof of existence. -/
def ordinary (h : D.Valid) := normal h.choose
def completed (h : D.Valid) := normal h.choose_spec.choose

theorem values (h : D.Valid) {f Λ : ℂ → ℂ} (H : D.Continues f Λ) :
    D.ordinary h = normal f ∧ D.completed h = normal Λ := by
  have h₀ := h.choose_spec.choose_spec
  have h₁ (s : ℂ) (hs : 1 < s.re) : h.choose s = f s :=
    (h₀.product s hs).unique (H.product s hs)
  exact ⟨normal_unique h₀.ordinary H.ordinary h₁,
    normal_unique h₀.completed H.completed (b := 1) fun s hs => by
      rw [h₀.completion s hs,H.completion s hs,h₁ s hs]⟩

theorem compare {D' : Factors} (h : D.Valid) (h' : D'.Valid)
    (hp : ∀ p, D.poly p = D'.poly p) (ha : ∀ s, D.scale s = D'.scale s) :
    D.ordinary h = D'.ordinary h' ∧ D.completed h = D'.completed h' := by
  have e : D = D' := by
    cases D
    cases D'
    exact congrArg₂ Factors.mk (funext hp) (funext ha)
  subst D'
  exact ⟨rfl,rfl⟩

end Factors
end
end Level23.Reciprocity
