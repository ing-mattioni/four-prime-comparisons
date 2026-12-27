import TraceComparison.Projection
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
The index Ω may run over prime powers. Only the match selector needs to
be supported on primes. Every moment is a convergent series for each s,
followed by a filter limit. No limit of the match proportions is assumed.
-/
noncomputable section
namespace TraceComparison.Moments
open Filter Finset Complex Projection
open scoped Topology

variable {ι Ω : Type} {L : Filter ι} {W : ι → Ω → ℝ} {a b : ℝ} {f g : Ω → ℝ}

/-- The weighted sum of f exists for each s and tends to a along L. -/
def Mean (L : Filter ι) (W : ι → Ω → ℝ) (f : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ A : ι → ℝ, (∀ s, HasSum (fun u => W s u * f u) (A s)) ∧ Tendsto A L (𝓝 a)

theorem Mean.add (hf : Mean L W f a) (hg : Mean L W g b) :
    Mean L W (fun u => f u + g u) (a+b) := by
  obtain ⟨A,hA,tA⟩ := hf
  obtain ⟨B,hB,tB⟩ := hg
  exact ⟨_, fun s => ((hA s).add (hB s)).congr_fun (fun u => mul_add _ _ _), tA.add tB⟩

theorem Mean.scale (r : ℝ) (hf : Mean L W f a) :
    Mean L W (fun u => r * f u) (r*a) := by
  obtain ⟨A,hA,tA⟩ := hf
  exact ⟨_, fun s => ((hA s).mul_left r).congr_fun (fun u => mul_left_comm _ _ _),
    tA.const_mul r⟩

theorem Mean.congr (hf : Mean L W f a) (he : ∀ u, f u = g u) (hab : a = b) :
    Mean L W g b := (funext he : f = g) ▸ hab ▸ hf

theorem Mean.sum_zero {n : ℕ} {F : Fin n → Ω → ℝ}
    (h : ∀ i, Mean L W (F i) 0) : Mean L W (fun u => ∑ i, F i u) 0 := by
  choose A hA tA using h
  refine ⟨fun s => ∑ i, A i s, fun s => ?_, ?_⟩
  · have hs : HasSum (fun u => ∑ i, W s u * F i u) (∑ i, A i s) :=
      hasSum_sum (f := fun i u => W s u * F i u) (a := fun i => A i s)
        (fun i _ => hA i s)
    exact hs.congr_fun (fun u => mul_sum _ _ _)
  · simpa only [sum_const_zero] using
      (tendsto_finset_sum (f := A) (a := fun _ => (0 : ℝ)) univ (fun i _ => tA i))

/-- The selected mass can omit prime powers or other observations. -/
structure Sample (ι Ω : Type) where
  weight : ι → Ω → ℝ
  pos : ∀ s u, 0 ≤ weight s u
  z : Ω → ℂ
  target : Ω → ℂ
  select : Ω → ℝ
  nonneg : ∀ u, 0 ≤ select u
  le_one : ∀ u, select u ≤ 1
  support : ∀ u, 0 < select u → z u = target u
  mass : ι → ℝ
  series : ∀ s, HasSum (fun u => weight s u * select u) (mass s)

def Majorized (L : Filter ι) (q : ι → ℝ) (c : ℝ) : Prop :=
  ∃ Q : ι → ℝ, (∀ s, q s ≤ Q s) ∧ Tendsto Q L (𝓝 c)

/-- The finitely many weighted cross-moments needed for projection.
The diagonal self term is subtracted before averaging. -/
def Orthogonal {n : ℕ} (L : Filter ι) (P : Sample ι Ω) (v : ℂ → Fin n → ℂ) : Prop :=
  ∀ i j, Mean L P.weight (fun u => error (v (P.z u)) (v (P.target u)) i j) 0

/-- Transfer a pointwise envelope to an upper bound, with no restriction
on whether the selected mass itself converges. -/
theorem projection {n : ℕ} {P : Sample ι Ω} {v : ℂ → Fin n → ℂ}
    (ho : Orthogonal L P v)
    (hp : ∀ u, 0 < energy (v (P.target u)))
    (hle : ∀ u, 1 / energy (v (P.target u)) ≤ f u)
    (hm : Mean L P.weight f a) : Majorized L P.mass a := by
  let e (i j : Fin n) (u : Ω) := error (v (P.z u)) (v (P.target u)) i j
  have he : Mean L P.weight (fun u => ∑ i, ∑ j, e i j u) 0 :=
    Mean.sum_zero (F := fun i u => ∑ j, e i j u)
      (fun i => Mean.sum_zero (F := e i) (ho i))
  obtain ⟨A, hA, tA⟩ := he.add hm
  refine ⟨A, fun s => ?_, by simpa only [zero_add] using tA⟩
  apply hasSum_le _ (P.series s) (hA s)
  intro u
  apply mul_le_mul_of_nonneg_left _ (P.pos s u)
  have hk : P.select u ≤ kernel (v (P.z u)) (v (P.target u)) := by
    rcases le_or_gt (P.select u) 0 with h|h
    · exact le_trans h (kernel_nonneg _ _)
    · rw [P.support u h, on_diagonal _ (hp u)]
      exact P.le_one u
  rw [expansion _ _ (hp u)] at hk
  exact le_trans hk (add_le_add_left (hle u) _)

variable {P : Sample ι Ω}

theorem zero_bound (hz : ∀ u, P.target u = 0)
    (ho : Orthogonal L P oddVec) (hn : Mean L P.weight (fun _ => 1) 1) :
    Majorized L P.mass (1/3) := by
  refine projection (f := fun _ => 1/3) ho ?_ ?_ ?_
  · intro u; rw [hz, energy_zero]; norm_num
  · intro u; rw [hz, energy_zero]
  · simpa only [mul_one] using hn.scale (1/3)

theorem support_bound (hx : ∀ u, normSq (P.target u) = 4)
    (ho : Orthogonal L P four) (hn : Mean L P.weight (fun _ => 1) 1) :
    Majorized L P.mass (1/30) := by
  refine projection (f := fun _ => 1/30) ho ?_ ?_ ?_
  · intro u; rw [energy_four]; exact H_pos (normSq_nonneg _)
  · intro u; rw [energy_four, hx]; norm_num [H]
  · simpa only [mul_one] using hn.scale (1/30)

theorem split_bound (hx : ∀ u, normSq (P.target u) ≤ 4)
    (ho : Orthogonal L P four) (hn : Mean L P.weight (fun _ => 1) 1)
    (h1 : Mean L P.weight (fun u => normSq (P.target u)) 2)
    (h2 : Mean L P.weight (fun u => normSq (P.target u)^2) 6) :
    Majorized L P.mass (4/15 - 1/1200) := by
  refine projection (f := fun u => envelope (normSq (P.target u))) ho ?_ ?_ ?_
  · intro u; rw [energy_four]; exact H_pos (normSq_nonneg _)
  · intro u; rw [energy_four]; exact quadratic_bound (normSq_nonneg _) (hx u)
  · apply (((hn.scale (1/2)).add (h1.scale (-71/600))).add (h2.scale (1/2400))).congr
    · intro u; unfold envelope; ring
    · norm_num

/-- The nontriviality of the first and second powers of the rotation
character is used only through the two zero means in this structure. -/
structure Rotation (L : Filter ι) (P : Sample ι Ω) where
  char : Ω → ℂ
  unitary : ∀ u, normSq (char u) = 1
  formula : ∀ u, normSq (P.target u) = 2 + 2 * (char u).re
  first : Mean L P.weight (fun u => (char u).re) 0
  second : Mean L P.weight (fun u => (char u ^ 2).re) 0

theorem rotation_bound (R : Rotation L P)
    (ho : Orthogonal L P four) (hn : Mean L P.weight (fun _ => 1) 1) :
    Majorized L P.mass (4/15 - 1/1200) := by
  have hc (u : Ω) : (R.char u).re ^ 2 + (R.char u).im ^ 2 = 1 := by
    simpa only [normSq_apply, sq] using R.unitary u
  apply split_bound _ ho hn
  · apply ((hn.scale 2).add (R.first.scale 2)).congr
    · intro u; rw [R.formula u]; ring
    · norm_num
  · apply (((hn.scale 6).add (R.first.scale 8)).add (R.second.scale 2)).congr
    · intro u; rw [R.formula u, sq (R.char u), mul_re]
      linarith only [hc u]
    · norm_num
  · intro u; rw [R.formula u]
    nlinarith [hc u, sq_nonneg ((R.char u).im)]

theorem Sample.mass_nonneg (A : Sample ι Ω) (s : ι) : 0 ≤ A.mass s :=
  hasSum_le (fun u => mul_nonneg (A.pos s u) (A.nonneg u)) hasSum_zero (A.series s)

variable {Γ : Type} {D : ι → ℝ} {S : Sample ι Ω} {I : Sample ι Γ}

/-- The normalization allows a vanishing error from the split-prime transfer. -/
def Partition (L : Filter ι) (D : ι → ℝ) (S : Sample ι Ω) (I : Sample ι Γ)
    (p : ℝ) : Prop :=
  Tendsto (fun s => D s + p * S.mass s + (1-p) * I.mass s) L (𝓝 1)

theorem combine [L.NeBot] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : Majorized L S.mass a) (hi : Majorized L I.mass b)
    (h : Partition L D S I p) : 1 - p*a - (1-p)*b ≤ liminf D L := by
  obtain ⟨A,hA,tA⟩ := hs
  obtain ⟨B,hB,tB⟩ := hi
  unfold Partition at h
  have ht := (h.sub (tA.const_mul p)).sub (tB.const_mul (1-p))
  have hD : IsBoundedUnder (· ≤ ·) L D := by
    apply isBoundedUnder_of_eventually_le (a := 2)
    filter_upwards [h.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with s h₁
    change D s + p * S.mass s + (1-p) * I.mass s < 2 at h₁
    linarith only [h₁, mul_nonneg hp (S.mass_nonneg s),
      mul_nonneg (sub_nonneg.mpr hp') (I.mass_nonneg s)]
  rw [← ht.liminf_eq]
  apply liminf_le_liminf _ ht.isBoundedUnder_ge hD.isCoboundedUnder_ge
  apply Eventually.of_forall
  intro s
  change D s + p * S.mass s + (1-p) * I.mass s - p*A s - (1-p)*B s ≤ D s
  linarith only [mul_le_mul_of_nonneg_left (hA s) hp,
    mul_le_mul_of_nonneg_left (hB s) (sub_nonneg.mpr hp')]

/-- The arithmetic inputs to the two analytic cases. All means and limits
are hypotheses on data. No automorphic theorems are postulated in Lean. -/
structure Data (ι Ω Γ : Type) where
  L : Filter ι
  proper : L.NeBot
  D : ι → ℝ
  split : Sample ι Ω
  off : Sample ι Γ
  split_norm : Mean L split.weight (fun _ => 1) 1
  off_norm : Mean L off.weight (fun _ => 1) 1
  zero : ∀ u, off.target u = 0
  off_orth : Orthogonal L off oddVec
  split_orth : Orthogonal L split four

/-- Rotation order > 2. This includes infinite rotation order. -/
theorem generic (A : Data ι Ω Γ) (R : Rotation A.L A.split)
    (part : Partition A.L A.D A.split A.off (1/2)) :
    7/10 + 1/2400 ≤ liminf A.D A.L := by
  letI := A.proper
  have H := combine (by norm_num) (by norm_num)
    (rotation_bound R A.split_orth A.split_norm)
    (zero_bound A.zero A.off_orth A.off_norm) part
  linarith

/-- Rotation order two, with the support quarter as the first sample. -/
theorem biquadratic (A : Data ι Ω Γ) (hx : ∀ u, normSq (A.split.target u) = 4)
    (part : Partition A.L A.D A.split A.off (1/4)) :
    89/120 ≤ liminf A.D A.L := by
  letI := A.proper
  have H := combine (by norm_num) (by norm_num)
    (support_bound hx A.split_orth A.split_norm)
    (zero_bound A.zero A.off_orth A.off_norm) part
  linarith

end TraceComparison.Moments
