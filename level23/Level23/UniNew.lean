module
public import Level23.UniComparison

/-! The conductor can be read from fixed vectors in the actual finite
Hilbert component, independently of the character exponent calculation. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section
local instance factUniNew (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable (v : Place)

/-- The compact level K₁(pⁿ). The invariance condition on the last row
is written in both directions. Level zero is GL₂(ℤₚ). -/
def levelAt (n : ℕ) (g : G (localRing v)) : Prop :=
  g ∈ Principal.ints v ∧ (0 < n →
    ∀ a ∈ ({g,g⁻¹} : Set (G (localRing v))),
      ‖a 1 0‖ ≤ ‖(prime v : localRing v)‖ ^ n ∧
      ‖a 1 1 - 1‖ ≤ ‖(prime v : localRing v)‖ ^ n)

theorem scalar_integral (t : (localRing v)ˣ) (ht : ‖t.val‖ = 1) :
    levelAt v 0 (scalar2 t) := by
  refine ⟨?_,by simp⟩
  change integralP v (scalar2 t)
  rw [scalar2_scaleP]
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [scale,ht]

variable (D : Datum)

theorem levelAt_le (n : ℕ) (hn : D.N.factorization (prime v) ≤ n)
    (g : G (localRing v)) (hg : levelAt v n g) : g ∈ D.K v := by
  let _ := D.spec v
  rw [← D.level_exponent] at hn
  by_cases hv : bad v
  · rw [ite_eq_left hv] at hn
    have hh := hg.2 hn
    have ht : ‖(prime v : localRing v)‖ ^ n < 1 :=
      pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one (by omega)
    have h (a) (ha : a ∈ ({g,g⁻¹} : Set (G (localRing v)))) :=
      And.intro ((hh a ha).1.trans_lt ht) ((hh a ha).2.trans_lt ht)
    exact ⟨⟨hg.1.1,fun _ => h _ (by simp)⟩,⟨hg.1.2,fun _ => h _ (by simp)⟩⟩
  exact (levelP_away hv g).mpr hg.1

theorem levelAt_exact (g : G (localRing v)) :
    levelAt v (D.N.factorization (prime v)) g ↔ g ∈ D.K v := by
  let _ := D.spec v
  refine ⟨levelAt_le v D _ le_rfl g,fun hg => ⟨level_le_ints v hg,?_⟩⟩
  rw [← D.level_exponent]
  split
  · rename_i h
    intro _
    have hem (a : G (localRing v)) (ha : a ∈ D.K v) := ha.1.2 h
    intro a ha
    have ha' : a ∈ D.K v := by
      rcases ha with rfl|ha
      · exact hg
      rw [Set.mem_singleton_iff.mp ha]
      exact (D.K v).inv_mem hg
    rw [pow_one,Padic.norm_p]
    have hb (x : localRing v) (hx : ‖x‖ < 1) : ‖x‖ ≤ (prime v : ℝ)⁻¹ := by
      simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).mp (by simpa using hx)
    exact ⟨hb _ (hem a ha').1,hb _ (hem a ha').2⟩
  simp

namespace Form
variable {D} (B : Form D)

def HasVector (n : ℕ) : Prop :=
  ∃ x : B.subspace (embedP v), x ≠ 0 ∧
    ∀ k, levelAt v n k → B.subaction (embedP v) k x = x

theorem conductor (n : ℕ) : B.HasVector v n ↔ D.N.factorization (prime v) ≤ n := by
  let _ := D.spec v
  constructor
  · rintro ⟨x,hx,h⟩
    rw [← D.level_exponent]
    by_cases hv : bad v
    · rw [ite_eq_left hv]
      by_contra! hn
      obtain rfl : n = 0 := by omega
      obtain ⟨t,ht,he⟩ := Spec.ω_bad (v := v) hv
      have hh := congrArg Subtype.val (h _ (scalar_integral v t ht))
      rw [B.subaction_apply,B.centerP] at hh
      have hω : D.localω v t = -1 := he
      rw [hω] at hh
      have hz : ((-1 : ℂ) - 1) • x.val = 0 := by rw [sub_smul,hh,one_smul,sub_self]
      exact hx (Subtype.ext ((smul_eq_zero.mp hz).resolve_left (by norm_num)))
    rw [ite_eq_right hv]
    exact Nat.zero_le _
  intro hn
  refine ⟨B.unit _,norm_ne_zero_iff.mp (by rw [B.norm_unit]; exact one_ne_zero),?_⟩
  intro k hk
  exact Subtype.ext ((B.local_pure v).fixed _ (levelAt_le v D n hn k hk))

theorem new_line (x : B.subspace (embedP v))
    (h : ∀ k, levelAt v (D.N.factorization (prime v)) k → B.subaction (embedP v) k x = x) :
    ∃ c : ℂ, x = c • B.unit (embedP v) := by
  let _ := D.spec v
  let P := D.parameter v
  obtain ⟨U,⟨he,hu⟩,_⟩ := B.finite_match v P
  obtain ⟨y,rfl⟩ := U.surjective x
  obtain ⟨c,hc⟩ := P.fixed_line y (fun k hk =>
    U.injective ((hu k y).trans (h k ((levelAt_exact v D k).mpr hk))))
  exact ⟨c,by rw [hc,map_smul,he]⟩

end Form
end
end Level23.Adelic.Uniform
