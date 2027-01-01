module
public import Level23.UniLocal
public import Level23.PSAllPrimes

/-! The local level and the normalized double coset representatives,
including a squarefree conductor with any number of ramified places. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section

local instance instPrimeCellLevel (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable (v : Place) [Spec v]

abbrev Ixp := {i : Option (Fin (prime v)) // ¬bad v ∨ i.isSome}

def upIndex (i : Fin (prime v)) : Ixp v := ⟨some i,Or.inr rfl⟩

def primeShift (i : Ixp v) : G (localRing v) :=
  match i.val with
  | none => scale 1 (uniformizer v)
  | some j => upper (-(j.val : localRing v)) * scale (uniformizer v) 1

theorem prime_up (i : Fin (prime v)) :
    primeShift v (upIndex v i) =
      upper (-(i.val : localRing v)) * scale (uniformizer v) 1 := rfl

theorem prime_down (h : ¬bad v ∨ (none : Option (Fin (prime v))).isSome) :
    primeShift v ⟨none,h⟩ = scale 1 (uniformizer v) := rfl

def condP (g : G (localRing v)) : Prop :=
  (∀ i j, ‖g i j‖ ≤ 1) ∧ (bad v → ‖g 1 0‖ < 1 ∧ ‖g 1 1-1‖ < 1)

omit [Spec v] in
private theorem small_prod (x y : localRing v) (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) :
    ‖x*y‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans_lt hx

omit [Spec v] in
private theorem small_sum (x y : localRing v) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x+y‖ < 1 := (Padic.nonarchimedean _ _).trans_lt (max_lt hx hy)

theorem condProd {g h : G (localRing v)} (hg : condP v g) (hh : condP v h) :
    condP v (g*h) := by
  constructor
  · intro i j
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    all_goals
      rw [norm_mul]
      exact (mul_le_mul (hg.1 _ _) (hh.1 _ _) (norm_nonneg _) zero_le_one).trans (by simp)
  intro hb
  obtain ⟨a,b⟩ := hg.2 hb
  obtain ⟨c,d⟩ := hh.2 hb
  rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,Matrix.mul_apply,Fin.sum_univ_two]
  constructor
  · rw [mul_comm (g 1 1)]
    exact small_sum v _ _ (small_prod v _ _ a (hh.1 _ _)) (small_prod v _ _ c (hg.1 _ _))
  · rw [add_sub_assoc,show g 1 1 * h 1 1 - 1 = (g 1 1 - 1)*h 1 1 + (h 1 1 - 1) by ring]
    exact small_sum v _ _ (small_prod v _ _ a (hh.1 _ _))
      (small_sum v _ _ (small_prod v _ _ b (hh.1 _ _)) d)

def levelP : Subgroup (G (localRing v)) where
  carrier := {g | condP v g ∧ condP v g⁻¹}
  one_mem' := by simp [condP]
  mul_mem' {g h} hg hh := ⟨condProd v hg.1 hh.1,by
    rw [mul_inv_rev]
    exact condProd v hh.2 hg.2⟩
  inv_mem' {g} hg := ⟨hg.2,by rw [inv_inv]; exact hg.1⟩

theorem levelP_iff (g : G (localRing v)) :
    g ∈ levelP v ↔ condP v g ∧ condP v g⁻¹ := Iff.rfl

theorem level_le_ints : levelP v ≤ Principal.ints v := by
  intro g hg
  rw [levelP_iff] at hg
  exact ⟨hg.1.1,hg.2.1⟩

theorem levelP_open : IsOpen (levelP v : Set (G (localRing v))) := by
  let S := {g : G (localRing v) | ‖g 1 0‖ < 1 ∧ ‖g 1 1 - 1‖ < 1}
  have a : Continuous (fun g : G (localRing v) => ‖g 1 0‖) := by fun_prop
  have b : Continuous (fun g : G (localRing v) => ‖g 1 1-1‖) := by fun_prop
  have ho : IsOpen S := (isOpen_lt a (continuous_const (y := 1))).inter
    (isOpen_lt b (continuous_const (y := 1)))
  apply (levelP v).isOpen_of_mem_nhds
  have ht := ((Principal.ints_open v).inter (ho.inter (ho.preimage continuous_inv))).mem_nhds
    (show (1 : G (localRing v)) ∈ _ from ⟨(Principal.ints v).one_mem,by simp [S]⟩)
  refine Filter.mem_of_superset ht ?_
  rintro g ⟨h,h₁,h₂⟩
  rw [SetLike.mem_coe,levelP_iff]
  exact ⟨⟨h.1,fun _ => h₁⟩,⟨h.2,fun _ => h₂⟩⟩

theorem levelP_compact : IsCompact (levelP v : Set (G (localRing v))) :=
  (Principal.ints_compact v).of_isClosed_subset (OpenSubgroup.isClosed
    (⟨levelP v,levelP_open v⟩ : OpenSubgroup (G (localRing v)))) (level_le_ints v)

variable {v}

theorem levelP_away (hv : ¬bad v) (g : G (localRing v)) :
    g ∈ levelP v ↔ (∀ i j, ‖g i j‖ ≤ 1) ∧ ∀ i j, ‖g⁻¹ i j‖ ≤ 1 := by
  simp [levelP_iff,condP,hv]

theorem upper_levelP (t : localRing v) (ht : ‖t‖ ≤ 1) : upper t ∈ levelP v := by
  apply (levelP_iff v _).mpr
  constructor <;> refine ⟨?_,?_⟩
  all_goals first | intro i j; fin_cases i <;> fin_cases j <;> simp [upper,ht] | simp [upper]

theorem scale_levelP (t : (localRing v)ˣ) (ht : ‖t.val‖ = 1) : scale t 1 ∈ levelP v := by
  apply (levelP_iff v _).mpr
  constructor <;> refine ⟨?_,?_⟩
  all_goals first | intro i j; fin_cases i <;> fin_cases j <;> simp [scale,ht] | simp [scale]

theorem lower_levelP (t : localRing v) (ht : ‖t‖ < 1) : lower t ∈ levelP v := by
  apply (levelP_iff v _).mpr
  constructor <;> refine ⟨?_,?_⟩
  all_goals first | intro i j; fin_cases i <;> fin_cases j <;> simp [lower,ht.le] | simp [lower,ht]

theorem weyl_good (hv : ¬bad v) : weylP v ∈ levelP v := by
  apply (levelP_away hv _).mpr
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [weylP]

end
end Level23.Adelic.Uniform
