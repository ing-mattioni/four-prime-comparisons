module
public import Level23.Rays
public import Level23.Reduction
public import Level23.Theta

/-! Exact prime representation numbers for both reduced forms of discriminant −23. -/
@[expose] public section
open OMA.P_mo_398280_R1_H4
namespace Level23
variable {p : ℕ} [hp : Fact p.Prime] {x y : ℤ}

private theorem q1_ne (h : x^2+x*y+6*y^2 = (p:ℤ)) : y ≠ 0 := by
  rintro rfl
  simp at h
  have hd : (p:ℤ) ∣ x^2 := h.symm ▸ dvd_refl _
  obtain ⟨d,rfl⟩ := (Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow hd
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hdv : (p:ℤ) ∣ 1 := by
    refine ⟨d^2, mul_left_cancel₀ hn ?_⟩
    linear_combination -h
  exact hp.out.not_dvd_one (by exact_mod_cast hdv)

private theorem q1_distinct (h : x^2+x*y+6*y^2 = (p:ℤ)) (hn : p ≠ 23) :
    2*x+y ≠ 0 := by
  intro he
  have hdv : (23:ℤ) ∣ (p:ℤ) := by
    refine ⟨x^2,?_⟩
    linear_combination (6*y-11*x)*he - h
  exact hn ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 23) hp.out).mp
    (by exact_mod_cast hdv)).symm

theorem principal_counts (h : x^2+x*y+6*y^2 = (p:ℤ)) (hn : p ≠ 23) :
    r1 p = 4 ∧ r2 p = 0 := by
  have hy := q1_ne h
  have hx := q1_distinct h hn
  have hno (z : ℤ × ℤ) : q2Int z ≠ ↑p := fun k ↦ Rays.disjoint h (u := z.1) (v := z.2) k
  refine ⟨?_, by simp [r2,hno]⟩
  unfold r1
  rw [← List.toFinset_card_of_nodup ((nodup_boxList p).filter _)]
  apply Finset.card_eq_four.mpr
  refine ⟨(x,y),(-x,-y),(-x-y,y),(x+y,-y),?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [ne_eq,Prod.mk.injEq]; omega)
  ext ⟨u,v⟩
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro ⟨_,hk⟩
    have := Rays.q1_lines h (u := u) (v := v) hk hy
    tauto
  · intro hh
    suffices he : q1Int (u,v) = ↑p from ⟨mem_boxList_of_q1 he,he⟩
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [q1Int] <;> linear_combination h

theorem secondary_counts (h : 2*x^2+x*y+3*y^2 = (p:ℤ)) :
    r1 p = 0 ∧ r2 p = 2 := by
  rcases hp.out.eq_two_or_odd with h2|ho
  · subst p
    exact ⟨r1_2,r2_2⟩
  have ho : Odd p := Nat.odd_iff.mpr ho
  have hno (z : ℤ × ℤ) : q1Int z ≠ ↑p := fun k ↦ Rays.disjoint (x := z.1) (y := z.2) k h
  refine ⟨by simp [r1,hno],?_⟩
  unfold r2
  rw [← List.toFinset_card_of_nodup ((nodup_boxList p).filter _)]
  apply Finset.card_eq_two.mpr
  refine ⟨(x,y),(-x,-y),?_,?_⟩
  · obtain ⟨z,hz⟩ := Rays.q2_odd h ho
    simp only [ne_eq, Prod.mk.injEq]
    omega
  ext ⟨u,v⟩
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro ⟨_,hk⟩
    exact Rays.q2_lines h (u := u) (v := v) hk ho
  · intro hh
    suffices he : q2Int (u,v) = ↑p from ⟨mem_boxList_of_q2 he,he⟩
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [q2Int] <;> linear_combination h

theorem ramified_counts : r1 23 = 2 ∧ r2 23 = 0 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h : (-1:ℤ)^2+(-1)*2+6*2^2 = ((23:ℕ):ℤ) := by norm_num
  have hno (z : ℤ × ℤ) : q2Int z ≠ ↑(23:ℕ) := fun k ↦ Rays.disjoint h (u := z.1) (v := z.2) k
  refine ⟨?_,by simp only [r2,hno,decide_false,List.filter_false,List.length_nil]⟩
  unfold r1
  rw [← List.toFinset_card_of_nodup ((nodup_boxList 23).filter _)]
  apply Finset.card_eq_two.mpr
  refine ⟨(-1,2),(1,-2),by decide,?_⟩
  ext ⟨u,v⟩
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro ⟨_,hk⟩
    have := Rays.q1_lines h (u := u) (v := v) hk (by decide)
    omega
  · intro hh
    suffices he : q1Int (u,v) = ↑(23:ℕ) from ⟨mem_boxList_of_q1 he,he⟩
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [q1Int]

end Level23
