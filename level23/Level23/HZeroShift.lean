module
public import Level23.HZeroContinuation
public import lineaB118.Extraction

/-! Conditional analytic part of the comparison at arbitrary integral
weight. Remove the polar factors from an entire numerator, then compare
with any independently constructed meromorphic continuation. -/
@[expose] public section
open Complex Topology Filter
namespace Level23.LineB
noncomputable section
open Reciprocity

theorem normal_translate {f : ℂ → ℂ} (h : Meromorphic f) (c s : ℂ) :
    normal (fun z => f (z - c)) s = normal f (s - c) := by
  have hn := meromorphicNFOn_toMeromorphicNFOn (fun z => f (z-c)) Set.univ (Set.mem_univ s)
  have hm : MeromorphicNFAt (normal f ∘ (· - c)) s :=
    meromorphicNFAt_comp_sub_const_iff_meromorphicNFAt.mpr
      (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ _))
  have ht : Tendsto (fun z => z - c) (𝓝[≠] s) (𝓝[≠] (s-c)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.sub continuous_const).continuousAt.tendsto :
      Tendsto (fun z => z - c) (𝓝 s) (𝓝 (s-c))).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun e => hz (sub_left_inj.mp e)
  have h₁ := normal_germ ((Meromorphic.meromorphic_fun_comp_sub_const_iff_meromorphic (c := c)).mpr h) s
  have h₂ := (normal_germ h (s-c)).comp_tendsto ht
  exact ((hn.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hm).mp
    (h₁.trans h₂.symm)).eq_of_nhds

variable {P : Type*}

def gammaProduct (μ : Multiset ℂ) (s : ℂ) :=
  (μ.map fun x => Gammaℝ (s + x)).prod

def unpolar (Λ : ℂ → ℂ) (t : ℕ) (s : ℂ) := Λ s / (s * (s-1))^t

theorem unpolar_meromorphic {Λ : ℂ → ℂ} (h : Differentiable ℂ Λ) (t : ℕ) :
    Meromorphic (unpolar Λ t) := by
  have hm := entire_mero h
  unfold unpolar
  fun_prop

theorem unpolar_eval {D : P → ℂ → ℂ} {μ : Multiset ℂ} {t : ℕ} {N : ℝ}
    {η : ℂ} {Λ : ℂ → ℂ} (h : Completed D μ (Multiset.replicate t 0) N η Λ)
    {s : ℂ} (hs : 1 < s.re) {y : ℂ} (hy : HasProd (fun p => (D p s)⁻¹) y) :
    unpolar Λ t s = (N : ℂ)^(s/2) * gammaProduct μ s * y := by
  have he := hy.unique (h.2.2.2.2.2 s hs)
  rw [polar_replicate,Multiset.prod_map_inv] at he
  have hn : (N : ℂ)^(s/2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr h.2.1.ne'))
  have hg : gammaProduct μ s ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨x,hx,heq⟩ := Multiset.mem_map.mp hz
    exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re]; linarith [h.1 x hx]) heq
  rw [he,unpolar]
  change Λ s / _ = _ * gammaProduct μ s *
    (Λ s * (gammaProduct μ s)⁻¹ / ((N : ℂ) ^ (s / 2) * _))
  rw [div_mul_eq_div_div_swap]
  field_simp

/-- If two constructions of the L-functions give the same shifted
finite data and scales then their meromorphic functions agree at all
points, using the canonical normalization also at the poles. -/
theorem meromorphic_shift (w : ℤ)
    (D B : P → ℂ → ℂ) (a b f g F G : ℂ → ℂ)
    (hd : ∀ p s, D p s = B p (s - w/2))
    (ha : ∀ s : ℂ, (w : ℝ)/2 + 1 < s.re → a s = b (s - w/2))
    (hf : Meromorphic f) (hg : Meromorphic g)
    (hF : Meromorphic F) (hG : Meromorphic G)
    (hf' : ∀ s : ℂ, (w : ℝ)/2 + 1 < s.re →
      HasProd (fun p => (D p s)⁻¹) (f s) ∧ F s = a s * f s)
    (hg' : ∀ z : ℂ, 1 < z.re → HasProd (fun p => (B p z)⁻¹) (g z) ∧ G z = b z * g z) :
    ∀ s : ℂ, normal f s = normal g (s-w/2) ∧ normal F s = normal G (s-w/2) := by
  have h (s : ℂ) (hs : (w : ℝ)/2 + 1 < s.re) :
      f s = g (s-w/2) ∧ F s = G (s-w/2) := by
    have hz : 1 < (s - w/2).re := by simp only [sub_re,div_ofNat_re,intCast_re]; linarith
    obtain ⟨h₁,h₂⟩ := hf' s hs
    simp only [hd] at h₁
    have h₃ := h₁.unique (hg' _ hz).1
    exact ⟨h₃,by rw [h₂,ha s hs,h₃,(hg' _ hz).2]⟩
  intro s
  rw [← normal_translate hg,← normal_translate hG]
  exact ⟨congrFun (normal_unique hf (by simpa using hg : Meromorphic (fun z => g (z-w/2)))
      (b := (w : ℝ)/2+1) fun s hs => (h s hs).1) s,
    congrFun (normal_unique hF (by simpa using hG : Meromorphic (fun z => G (z-w/2)))
      (b := (w : ℝ)/2+1) fun s hs => (h s hs).2) s⟩

end
end Level23.LineB
