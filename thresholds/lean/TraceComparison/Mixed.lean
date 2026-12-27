import TraceComparison.Gap
import TraceComparison.Counts
import TraceComparison.Endpoint

/-!
# Mixed comparisons through 45/64

The objects of this theorem are explicit moment or finite counting models.
Attaching one of these models to a given automorphic pair is a separate
arithmetic problem. In particular there is no assumption of automorphy here.
-/
noncomputable section
namespace TraceComparison.Mixed
open Filter Complex Moments Counts

inductive Branch where
  | generic
  | biquadratic
  | infinite
  | tetra (m : ℕ)
  | octa (m : ℕ)
  | parity (m : ℕ)
  | sign (m n : ℕ) (linked : Bool)
  deriving DecidableEq

/-- r is the fraction of potential nonzero matches passing the determinant
test. Zeros are included irrespective of r. -/
def rate (p : Projective.Model) (m : ℕ) (r : ℝ) : ℝ :=
  ((Projective.zero48 p m : ℝ) + Projective.nonzero48 p m * r) / (48*m)

theorem rate_le (p : Projective.Model) (m : ℕ) {r : ℝ} (hr : r ≤ 1) :
    rate p m r ≤ upper p m := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (Projective.nonzero48 p m))
  linarith

/-- Admissible input after the arithmetic reduction. In the parity case
the exceptional order two is to be presented over the sign field.
For the sign case n = 0 encodes infinite order. -/
inductive Fits : Branch → ℝ → Prop where
  | generic {ι Ω Γ : Type} (A : Data ι Ω Γ) (R : Rotation A.L A.split)
      (h3 : Gap.ThirdMoment R) (part : Partition A.L A.D A.split A.off (1/2)) :
      Fits .generic (liminf A.D A.L)
  | biquadratic {ι Ω Γ : Type} (A : Data ι Ω Γ)
      (hx : ∀ u, normSq (A.split.target u) = 4)
      (part : Partition A.L A.D A.split A.off (1/4)) :
      Fits .biquadratic (liminf A.D A.L)
  | infinite {f : Projective.Fibre} (hf : f = .even ∨ f = .full ∨ f = .odd) :
      Fits .infinite (1 - inert f)
  | tetra {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
      Fits (.tetra m) (1 - inert .even - rate .tetra m r / 2)
  | octa {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
      Fits (.octa m) (1 - inert .full - rate .octa m r / 2)
  | parity {m : ℕ} (hm : 4 ≤ m) (he : m % 2 = 0) {r : ℝ}
      (hr : 0 ≤ r) (hr' : r ≤ 1) :
      Fits (.parity m) (1 - inert .full - rate .quadratic m r / 2)
  | sign {m n : ℕ} {linked : Bool} (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) :
      Fits (.sign m n linked) (1 - inert .odd - Counts.split m n linked / 2)

variable {c : Branch} {d : ℝ}

/-- The only models through the new endpoint use the octahedral sign field. -/
theorem reduction (h : Fits c d) :
    45/64 < d ∨ ∃ (m n : ℕ) (l : Bool), c = .sign m n l ∧
      2 ≤ m ∧ (l = true → 3 ∣ m) ∧ d = Sign.density m n l := by
  obtain ⟨he,hf,ho⟩ := inert_values
  cases h with
  | generic A R h3 part => left; linarith only [Gap.strict_generic A R h3 part]
  | biquadratic A hx part => left; linarith only [Moments.biquadratic A hx part]
  | infinite hs =>
    left; rcases hs with rfl|rfl|rfl <;> linarith only [he,hf,ho]
  | @tetra m hm r _ hr =>
    left; linarith only [he, rate_le .tetra m hr, tetra_upper hm]
  | @octa m hm r _ hr =>
    left; linarith only [hf, rate_le .octa m hr, octa_upper hm]
  | @parity m hm h2 r _ hr =>
    left; linarith only [hf, rate_le .quadratic m hr, quadratic_upper hm h2]
  | @sign m n l hm hl =>
    exact Or.inr ⟨m,n,l,rfl,hm,hl,by rw [ho, ← sign_eq hm hl]; ring⟩

theorem sharp (h : Fits c d) : 9/16 ≤ d := by
  rcases reduction h with h | ⟨m,n,l,_,hm,hl,rfl⟩
  · linarith
  · exact Sign.density_bound hm hl

theorem equality (h : Fits c d) : d = 9/16 ↔ c = .sign 3 1 true := by
  constructor
  · intro he
    rcases reduction h with h | ⟨m,n,l,rfl,hm,hl,rfl⟩
    · linarith
    · obtain ⟨rfl,rfl,rfl⟩ := (Sign.density_eq hm hl).mp he
      rfl
  · rintro rfl
    cases h with
    | sign hm hl =>
      rw [inert_values.2.2, ← (Sign.density_eq hm hl (n := 1)).mpr ⟨rfl,rfl,rfl⟩,
        ← sign_eq hm hl]
      ring

theorem endpoint (h : Fits c d) : d = 45/64 ↔ c = .sign 3 4 true ∨ c = .sign 12 3 true := by
  constructor
  · intro he
    rcases reduction h with h | ⟨m,n,l,rfl,hm,hl,rfl⟩
    · linarith
    · rcases (Sign.at_endpoint hm hl).mp he with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> simp
  · rintro (rfl | rfl) <;> cases h with
    | sign hm hl =>
      rw [inert_values.2.2, show (1:ℝ) - 1/4 = 3/4 by norm_num, sign_eq hm hl]
      apply (Sign.at_endpoint hm hl).mpr
      simp [Sign.nextRows]

theorem through_endpoint (h : Fits c d) (hd : d ≤ 45/64) :
    Sign.spectrum d ∨ d = 45/64 := by
  rcases reduction h with h | ⟨m,n,l,_,hm,hl,rfl⟩
  · linarith
  · exact (Sign.through_endpoint hm hl hd).imp_right And.right

theorem gap (h : Fits c d) : d ≤ 403/576 ∨ 45/64 ≤ d := by
  rcases lt_or_ge d (45/64) with hlt | hge
  · exact Or.inl (Sign.spectrum_max ((through_endpoint h hlt.le).resolve_right hlt.ne))
  · exact Or.inr hge

theorem excludes_seven_tenths (h : Fits c d) : d ≠ 7/10 := by
  rcases gap h with h | h <;> intro he <;> linarith

theorem sign_input {m n : ℕ} {l : Bool} (hm : 2 ≤ m) (hl : l = true → 3 ∣ m) :
    Fits (.sign m n l) (Sign.density m n l) := by
  have hh := Fits.sign (n := n) hm hl
  rw [inert_values.2.2, show (1:ℝ) - 1/4 = 3/4 by norm_num, sign_eq hm hl] at hh
  exact hh

/-- This converse concerns realization by model parameters. -/
theorem classification (d : ℝ) :
    ((∃ c, Fits c d) ∧ d ≤ 45/64) ↔ Sign.spectrum d ∨ d = 45/64 := by
  constructor
  · rintro ⟨⟨c,h⟩,hd⟩
    exact through_endpoint h hd
  · rintro (hd|rfl)
    · obtain ⟨m,n,l,hm,_,hl,rfl⟩ := Sign.finite_witness hd
      exact ⟨⟨_,sign_input hm hl⟩,by linarith only [Sign.spectrum_max hd]⟩
    · have h := sign_input (m := 3) (n := 4) (l := true) (by decide) (by decide)
      rw [(Sign.at_endpoint (by decide : 2 ≤ 3) (by decide : true = true → 3 ∣ 3)
        (n := 4)).mpr (by simp [Sign.nextRows])] at h
      exact ⟨⟨_,h⟩,le_rfl⟩

theorem original_cutoff (d : ℝ) :
    ((∃ c, Fits c d) ∧ d ≤ 7/10) ↔ Sign.spectrum d := by
  constructor
  · rintro ⟨⟨c,h⟩,hd⟩
    exact (through_endpoint h (by linarith)).resolve_right (by linarith)
  · intro hd
    exact ⟨((classification d).mpr (Or.inl hd)).1,(Sign.spectrum_iff d |>.mp hd).1⟩

end TraceComparison.Mixed
