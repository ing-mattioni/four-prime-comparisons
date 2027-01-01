module
public import Level23.UniFrame
public import Level23.UniCellShift
public import Level23.UniHilbAction

/-! Classical Hecke identities give the local eigenvector equations in the
actual right regular action, also for the U operator at a conductor prime. -/
@[expose] public section
open NumberField IsDedekindDomain OMA.Mo131814
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section

namespace Datum
variable (D : Datum) (v : Place)

abbrev Indices := @Ixp v (D.spec v)
abbrev shift (i : D.Indices v) := @primeShift v (D.spec v) i
abbrev eigenvalue := (Real.sqrt (prime v) : ℂ) * D.a (prime v)
def sumAt (x : G A) := ∑ i : D.Indices v, D.lift (x * embedP v (D.shift v i))

theorem χ_zero (p : ℕ) (hp : p.Prime) (hd : p ∣ D.N) : D.χ p = 0 := by
  apply MulChar.map_nonunit
  rwa [ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd,not_not]

theorem sumAt_base (g : G ℝ) (hg : 0 < g.det.val) :
    D.sumAt v (join g 1) = D.eigenvalue v * D.lift (join g 1) := by
  let _ := D.spec v
  have he := D.real_eigen (prime v) (hpv v) g hg
  have hb : D.lift (join g 1) = LevelN.realValue D.form g := by
    rw [lift, LevelN.lift_base,arch_join]
    · rw [finite_join]
      exact (LevelN.K1 D.N).one_mem
    · rwa [arch_join]
  rw [hb]
  unfold sumAt
  by_cases hv : bad v
  · let e : Fin (prime v) ≃ Ixp v := Equiv.ofBijective
      (fun i ↦ ⟨some i, Or.inr rfl⟩) (by
        constructor
        · intro i j h
          exact Option.some.inj (congrArg Subtype.val h)
        · rintro ⟨i, hi⟩
          cases i with
          | none => simp [hv] at hi
          | some i => exact ⟨i,rfl⟩)
    rw [D.χ_zero _ (hpv v) hv,zero_mul,zero_add] at he
    rw [← Equiv.sum_comp e]
    exact (Finset.sum_congr rfl fun i _ => D.translate_up v g hg i).trans he
  · let e : Option (Fin (prime v)) ≃ Ixp v :=
      { toFun := fun i ↦ ⟨i, Or.inl hv⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Equiv.sum_comp e,Fintype.sum_option]
    exact (congrArg₂ (· + ·) (D.translate_down v g hg hv)
      (Finset.sum_congr rfl fun i _ => D.translate_up v g hg i)).trans he

theorem sumAt_right (x k : G A) (ha : arch k = 1) (hk : finitePart k ∈ LevelN.K1 D.N) :
    D.sumAt v (x*k) = D.sumAt v x := by
  let _ := D.spec v
  obtain ⟨σ,hσ⟩ := shift_perm (atP v (finitePart k)) ((D.level_all _).mp hk v)
  unfold sumAt
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun i => D.lift (x * embedP v (D.shift v i))))
  apply Finset.sum_congr rfl
  intro i _
  let t := (embedP v (D.shift v (σ i)))⁻¹ * (k * embedP v (D.shift v i))
  have ht : arch t = 1 := by simp [t,ha,arch_embedP]
  have hl : finitePart t ∈ LevelN.K1 D.N := by
    apply (D.level_all _).mpr
    intro w
    simp only [t,map_mul,map_inv,finite_embedP]
    by_cases hw : w = v
    · subst w
      rw [atP_self, atP_self]
      exact hσ i
    rw [atP_ne hw,atP_ne hw,inv_one,one_mul,mul_one]
    exact (D.level_all _).mp hk w
  have hr := D.props.right (x * embedP v (D.shift v (σ i))) t ht hl
  rw [show x * embedP v (D.shift v (σ i)) * t = x * k * embedP v (D.shift v i) by
    simp only [t,mul_assoc,mul_inv_cancel_left]] at hr
  exact hr

theorem sumAt_eigen (x : G A) : D.sumAt v x = D.eigenvalue v * D.lift x := by
  obtain ⟨q,hq⟩ := LevelN.decomposition D.N x
  have hleft : D.sumAt v (diagonal q*x) = D.sumAt v x := by
    unfold sumAt
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc]
    exact D.props.left q _
  let g := qReal q * arch x
  let k := join 1 (qFinite q * finitePart x)
  have ha : arch k = 1 := arch_join _ _
  have hk : finitePart k ∈ LevelN.K1 D.N := by
    rw [show finitePart k = _ from finite_join _ _]
    exact hq.1
  have h : diagonal q * x = join g 1 * k := by
    rw [← join_parts (diagonal q * x),← join_parts (join g 1 * k)]
    simp only [k,g,map_mul,arch_diag,finite_diag,arch_join,finite_join,one_mul,mul_one]
  rw [← hleft,lift,← D.props.left q x,h,D.sumAt_right _ _ _ ha hk,D.props.right _ _ ha hk]
  exact D.sumAt_base v g hq.2

end Datum

namespace Form
variable {D : Datum} (B : Form D) (v : Place)

theorem hecke :
    ∑ i : D.Indices v, B.π (embedP v (D.shift v i)) B.vector = D.eigenvalue v • B.vector := by
  simp_rw [π_vector]
  rw [← map_sum,vector,← map_smul]
  apply congrArg B.embed
  apply Subtype.ext
  funext x
  simp only [Submodule.coe_sum,Finset.sum_apply]
  exact D.sumAt_eigen v x

theorem fixedP (k : G (localRing v)) (hk : k ∈ D.K v) :
    B.π (embedP v k) B.vector = B.vector := by
  apply B.vector_level _ (arch_embedP _ _)
  rw [finite_embedP, D.single_level]
  exact hk

theorem centerP (t : (localRing v)ˣ) (x : B.H) :
    B.π (embedP v (scalar2 t)) x = D.localω v t • x := by
  rw [← toPadic_fromPadic t,embedP_scalar,B.center,D.localω_at]
  rfl

end Form
end
end Level23.Adelic.Uniform
