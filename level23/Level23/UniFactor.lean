module
public import Level23.UniMixed
public import Level23.UniHilbHardy

/-! The mixed adelic coefficient of a simultaneous eigenvector is
determined by its value at the identity. No dimension assumption on
the space of classical forms of the given level is made. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Automorphic (inc infinityCoeff)
open Automorphic.Form (realInc)

namespace Datum
variable (D : Datum)
abbrev localCoeff (v : Place) := @Param.coeff v (D.spec v) (D.parameter v)

theorem local_one (v : Place) (k : G (localRing v)) (hk : k ∈ D.K v) :
    D.localCoeff v k = 1 := by
  let _ := D.spec v
  have he := (D.parameter v).coeff_right 1 k hk
  rw [one_mul,(D.parameter v).coeff_one] at he
  exact he

def product (g : G A) : ℂ :=
  infinityCoeff (arch g) * ∏' v, D.localCoeff v (atP v (finitePart g))

theorem coeff_prod (f : G F) (L : List Place) (hn : L.Nodup) (k : LevelN.K1 D.N)
    (hk : f = (L.map fun v => singleP v (atP v f)).prod * k.val) :
    (∏' v, D.localCoeff v (atP v f)) = (L.map fun v => D.localCoeff v (atP v f)).prod := by
  let s : Finset Place := ⟨L,hn⟩
  have hs : ∀ v ∉ s, D.localCoeff v (atP v f) = 1 := by
    intro v hv
    apply D.local_one
    have hc := congrArg (atP v) hk
    rw [map_mul,atP_product f L hn v,ite_eq_right (show v ∉ L from hv),one_mul] at hc
    rw [hc]
    exact (D.level_all _).mp k.property v
  have hp : HasProd (fun v => D.localCoeff v (atP v f))
      (∏ v ∈ s, D.localCoeff v (atP v f)) := hasProd_prod_of_ne_finset_one hs
  rw [hp.tprod_eq]
  rfl
end Datum

namespace Form
variable {D : Datum} (B : Form D)

theorem mixed_product {x : B.H} (hx : ∀ v, B.LocalLine v x)
    (f : G F) (g : G ℝ) (L : List Place) (hn : L.Nodup) :
    inner ℂ x (B.π (inc (L.map fun v => singleP v (atP v f)).prod * realInc g) B.pure) =
      inner ℂ x (B.archRep g B.pure) * (L.map fun v => D.localCoeff v (atP v f)).prod := by
  induction L with
  | nil => simp [archRep]
  | cons v L ih =>
    rw [List.nodup_cons] at hn
    let a := inc (L.map fun w => singleP w (atP w f)).prod * realInc g
    have hc (s) : Commute (embedP v s) a := by
      apply Commute.mul_right _ (embedP_real v _ ⟨s,rfl⟩ g)
      rw [map_list_prod]
      apply Commute.list_prod_right
      intro m hm
      simp only [List.mem_map] at hm
      obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hm
      exact embedP_commute (v := v) (w := w) (fun e => hn.1 (e ▸ hw)) s (atP w f)
    have h := B.mixed_scalar v (hx v) (B.local_translate v (B.local_pure v) a hc) (atP v f)
    simp only [List.map_cons,List.prod_cons,map_mul inc,mul_assoc]
    rw [B.mul_act]
    refine h.trans ?_
    unfold a
    rw [ih hn.2]
    ring

theorem global_mixed (hh : B.ArchHolomorphic) {x : B.H} (hx : ∀ v, B.LocalLine v x)
    (hw : B.WeightLine x) (g : G A) :
    inner ℂ x (B.π g B.pure) = inner ℂ x B.pure * D.product g := by
  obtain ⟨L,hn,k,hk⟩ := D.factor (finitePart g)
  let a := (L.map fun v => singleP v (atP v (finitePart g))).prod
  have he : inc a * realInc (arch g) * inc k.val = g := by
    rw [← join_parts (inc a * realInc (arch g) * inc k.val)]
    simp only [map_mul,show ∀ y, inc y = join 1 y from fun _ => rfl,
      show ∀ y, realInc y = join y 1 from fun _ => rfl,arch_join,finite_join,one_mul,mul_one]
    rw [show a * k.val = finitePart g from hk.symm,join_parts]
  have hl : B.π (inc k.val) B.pure = B.pure := by
    rw [pure,map_smul,B.vector_level (inc k.val) (arch_join 1 _) (by
      change finitePart (join 1 k.val) ∈ _
      rw [finite_join]
      exact k.property)]
  have heq : B.π g B.pure = B.π (inc a * realInc (arch g)) B.pure := by
    exact (congrArg (fun z => B.π z B.pure) he.symm).trans
      ((B.mul_act _ _ _).trans (congrArg (B.π _) hl))
  rw [heq,Datum.product,D.coeff_prod _ L hn k hk]
  unfold a
  rw [B.mixed_product hx _ _ _ hn,B.eigen_coefficient hh hw]
  ring

theorem global_coefficient (hh : B.ArchHolomorphic) (g : G A) :
    inner ℂ B.pure (B.π g B.pure) = D.product g := by
  rw [B.global_mixed hh B.local_pure B.pure_rot,inner_self_eq_norm_sq_to_K,B.norm_pure]
  simp

end Form
end
end Level23.Adelic.Uniform
