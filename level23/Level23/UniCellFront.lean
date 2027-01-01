module
public import Level23.UniCellSum

/-! Coset selection on the last column. A ramified level cannot select the extra cell. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section

local instance instPrimeCellFront (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable (v : Place) [Spec v]

def front (i : Ixp v) : G (localRing v) :=
  match i.val with
  | none => weylP v
  | some j => upper (-(j.val : localRing v))

def tailM (i : Ixp v) : G (localRing v) :=
  match i.val with
  | none => weylP v
  | some _ => 1

theorem front_mem (i : Ixp v) : front v i ∈ levelP v := by
  rcases i with ⟨_|i,hi⟩
  · exact weyl_good (by simpa using hi)
  exact upper_levelP _ (by simpa using Orbit.nat_bound v i.val)

theorem tail_mem (i : Ixp v) : tailM v i ∈ levelP v := by
  rcases i with ⟨_|i,hi⟩
  · exact weyl_good (by simpa using hi)
  exact (levelP v).one_mem

theorem shift_decomp (i : Ixp v) :
    primeShift v i = front v i * scale (uniformizer v) 1 * tailM v i := by
  rcases i with ⟨_|i,hi⟩
  · simp [primeShift,front,tailM,weylP_scale,mul_assoc,weylP_mul_self]
  simp [primeShift,front,tailM]

theorem front_some (g : G (localRing v)) (i : Fin (prime v)) :
    ((front v (upIndex v i))⁻¹ * g) 0 1 = g 0 1 + (i.val : localRing v) * g 1 1 := by
  simp [front,upIndex,upper,Matrix.mul_apply,Fin.sum_univ_two]

theorem front_select (g : G (localRing v)) (hg : g ∈ levelP v) :
    ∃ i : Ixp v, ‖((front v i)⁻¹ * g) 0 1‖ < 1 := by
  by_cases hu : ‖g 1 1‖ < 1
  · have hb : ¬bad v := by
      intro h
      have hh := ((levelP_iff v _).mp hg).1.2 h
      have he := Padic.norm_eq_of_norm_sub_lt_right
        (show ‖g 1 1-1‖ < ‖(1 : localRing v)‖ by simpa using hh.2)
      simp [he] at hu
    exact ⟨⟨none,.inl hb⟩,by simpa [front,weylP,Matrix.mul_apply,Fin.sum_univ_two] using hu⟩
  have ha := ((levelP_iff v _).mp hg).1.1
  have he := le_antisymm (ha 1 1) (not_lt.mp hu)
  have hn : g 1 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hx : ‖-g 0 1 / g 1 1‖ ≤ 1 := by rw [norm_div,norm_neg,he,div_one]; exact ha _ _
  obtain ⟨i,hi,_⟩ := Principal.residue v _ hx
  refine ⟨upIndex v i,?_⟩
  rw [front_some,← norm_neg, show -(g 0 1 + (i.val : localRing v) * g 1 1) =
    (-g 0 1 / g 1 1 - (i.val : localRing v)) * g 1 1 by rw [sub_mul,div_mul_cancel₀ _ hn];ring,
    norm_mul,he,mul_one]
  exact hi

theorem front_unique (i j : Ixp v) (h : ‖((front v i)⁻¹ * front v j) 0 1‖ < 1) : i = j := by
  apply Subtype.ext
  rcases i with ⟨_|i,hi⟩ <;> rcases j with ⟨_|j,hj⟩
  · rfl
  · simp [front,weylP,upper,Matrix.mul_apply,Fin.sum_univ_two] at h
  · simp [front,weylP,upper,Matrix.mul_apply,Fin.sum_univ_two] at h
  apply congrArg some
  apply (Principal.residue v _ (Orbit.nat_bound v i.val)).unique
  · simp
  simpa [front,upper,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg,add_comm] using h

end
end Level23.Adelic.Uniform
