import TraceComparison.Moments
import TraceComparison.Twist

/-!
Transfer to weighted observations through a finite partition. For primes
the intended labels are conjugacy-invariant data. The input asks for the
distribution of labels, never for a choice of uniformly distributed
Frobenius representatives. A Dirichlet weighting can include 1/L_s.
-/
noncomputable section
namespace TraceComparison.Transfer
open Moments Finset Filter ComplexPair Cubic
open scoped Classical Topology

variable {ι Ω α β : Type} {L : Filter ι} {W : ι → Ω → ℝ}

def ind (p : Prop) : ℝ := if p then 1 else 0

def share (s : List α) (p : α → Prop) : ℝ :=
  (s.countP (fun g => decide (p g)) : ℝ) / s.length

structure Law (L : Filter ι) (W : ι → Ω → ℝ) (s : List α)
    (key : α → β) (obs : Ω → β) : Prop where
  cover : ∀ u, obs u ∈ s.map key
  freq : ∀ b, Mean L W (fun u => ind (obs u = b)) (share s (fun g => key g = b))

private theorem sum_mean {T : Finset β} {F : β → Ω → ℝ} {a : β → ℝ}
    (h : ∀ b, Mean L W (F b) (a b)) :
    Mean L W (fun u => ∑ b ∈ T, F b u) (∑ b ∈ T, a b) := by
  choose A hA tA using h
  refine ⟨fun s => ∑ b ∈ T, A b s, fun s => ?_, ?_⟩
  · have hs : HasSum (fun u => ∑ b ∈ T, W s u * F b u) (∑ b ∈ T, A b s) :=
      hasSum_sum (f := fun b u => W s u * F b u) (a := fun b => A b s)
        (fun b _ => hA b s)
    exact hs.congr_fun (fun u => mul_sum _ _ _)
  · exact tendsto_finset_sum T (fun b _ => tA b)

private theorem sum_ind (T : Finset β) (p : β → Prop) (b : β) (hb : b ∈ T) :
    (∑ c ∈ T, ind (p c) * ind (b = c)) = ind (p b) := by
  simp only [ind, mul_ite, mul_one, mul_zero, sum_ite_eq, hb, if_true]

private theorem counts (s : List α) (key : α → β) (p : β → Prop)
    (T : Finset β) (hc : ∀ a ∈ s, key a ∈ T) :
    (∑ b ∈ T, ind (p b) * (s.countP (fun g => decide (key g = b)) : ℝ)) =
    (s.countP (fun g => decide (p (key g))) : ℝ) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ht : ∀ x ∈ s, key x ∈ T := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have ha := hc a (List.mem_cons_self ..)
    simp only [List.countP_cons, decide_eq_true_eq, Nat.cast_add, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, mul_add, sum_add_distrib]
    rw [ih ht]
    exact congrArg (_ + ·) (sum_ind T p (key a) ha)

theorem event {s : List α} {key : α → β} {obs : Ω → β}
    (law : Law L W s key obs) (p : β → Prop) :
    Mean L W (fun u => ind (p (obs u))) (share s (fun g => p (key g))) := by
  let T := (s.map key).toFinset
  have hc : ∀ a ∈ s, key a ∈ T := fun a ha =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have he := sum_mean (T := T) (F := fun b u => ind (p b) * ind (obs u = b))
    (a := fun b => ind (p b) * share s (fun g => key g = b))
    (fun b => (law.freq b).scale _)
  apply he.congr
  · exact fun u => sum_ind T p (obs u) (List.mem_toFinset.mpr (law.cover u))
  · simp only [share, ← mul_div_assoc, ← sum_div, counts s key p T hc]

/-- At the good primes these two labels come from the projective
factorization type and the matrix trace reduced modulo three. -/
abbrev Label := Shape × ℕ
def label (g : Mat ℕ) : Label := (shape g,(g.a+g.d)%3)
def first (b : Label) : ℂ := (traceTable b.1 b.2).1
def second (b : Label) : ℂ := embed (traceTable b.1 b.2).2

theorem read_label (g : Mat ℕ) (hg : g ∈ gl) :
    first (label g) = tr (D g) ∧ second (label g) = tr (O g) := by
  obtain ⟨hd,ho⟩ := trace_rule g hg
  rw [tr_D, tr_O, hd, ho, embed_scale]
  change _ ∧ embed (residueTable g).2 = _
  exact ⟨rfl, by push_cast; ring⟩

theorem untwisted {obs : Ω → Label} (law : Law L W gl label obs) :
    Mean L W (fun u => ind (first (obs u) ≠ second (obs u))) (9/16) := by
  have h := event law (fun b => first b ≠ second b)
  have he : gl.countP (fun g => @decide (first (label g) ≠ second (label g)) (Classical.propDecidable _)) =
      gl.countP (fun g => !agree g) := by
    apply List.countP_congr
    intro g hg
    obtain ⟨h₁,h₂⟩ := read_label g hg
    simp [h₁,h₂,Ne,trace_agreement]
  apply h.congr (by intro; rfl)
  rw [share, he, trace_counts.2, gl_length]
  norm_num

def twistedLabel (a : Twist.Element) : Label × Fin 8 := (label a.1, a.2)

theorem twisted {obs : Ω → Label × Fin 8} (law : Law L W Twist.elements twistedLabel obs) :
    Mean L W (fun u => ind (Twist.chi (obs u).2 * first (obs u).1 ≠ second (obs u).1))
      (45/64) := by
  let p := fun b : Label × Fin 8 => Twist.chi b.2 * first b.1 ≠ second b.1
  have he : Twist.count (fun a => p (twistedLabel a)) =
      Twist.count (fun a => tr (Twist.twistedD a) ≠ tr (Twist.liftedO a)) := by
    unfold Twist.count
    apply List.countP_congr
    intro a ha
    obtain ⟨h₁,h₂⟩ := read_label _ ((Twist.mem_elements a).mp ha)
    simp [p, twistedLabel, h₁, h₂, Twist.trace_twist, Twist.liftedO]
  apply (event law p).congr (by intro; rfl)
  change (Twist.count (fun a => p (twistedLabel a)) : ℝ) / Twist.elements.length = _
  rw [he, Twist.disagreement_count, Twist.elements_length]
  norm_num

end TraceComparison.Transfer
