module
public import Level23.UniSimple
public import Level23.UniFamily

/-! Distinct normalized levels force the entire space of intertwining
operators to vanish, even before imposing boundedness. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section

namespace Datum
variable {D E : Datum}

theorem divides_of_center (h : ∀ v, D.localω v = E.localω v) : D.N ∣ E.N := by
  rw [← Nat.prod_primeFactors_of_squarefree D.squarefree,
    Nat.prod_primeFactors_dvd_iff E.positive.ne']
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨hp,?_,E.positive.ne'⟩
  let v : Place := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  have he : prime v = p := congrArg Subtype.val
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
  by_contra hn
  obtain ⟨t,ht,ht'⟩ := (D.spec v).ω_bad (show prime v ∣ D.N by rwa [he])
  have hg := (E.spec v).ω_good (show ¬prime v ∣ E.N by rwa [he]) t ht
  change D.localω v t = -1 at ht'
  change E.localω v t = 1 at hg
  rw [h v,hg] at ht'
  norm_num at ht'

theorem equal_level (h : ∀ v, D.localω v = E.localω v) : D.N = E.N :=
  Nat.dvd_antisymm (divides_of_center h) (divides_of_center fun v => (h v).symm)

end Datum

theorem no_intertwiner {D E : Datum} (h : D.N ≠ E.N) (B : Form D) (C : Form E)
    (T : B.H →ₗ[ℂ] C.H) (ht : ∀ g x, T (B.π g x) = C.π g (T x)) : T = 0 := by
  by_contra hn
  apply h
  apply Datum.equal_level
  intro v
  ext t
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! hz
    exact hn (LinearMap.ext hz)
  have he := ht (embedP v (scalar2 t)) x
  rw [B.centerP,C.centerP,map_smul] at he
  exact (smul_left_injective ℂ hx) he

end
end Level23.Adelic.Uniform

namespace Level23.Artin.CubicFamily
open Level23.Adelic.Uniform
noncomputable section

abbrev System.model {m : Parameter} (h : System m) := petersson h.datum

def Disjoint {m n : Parameter} (h : System m) (k : System n) : Prop :=
  ∀ T : h.model.H →ₗ[ℂ] k.model.H,
    (∀ g x, T (h.model.π g x) = k.model.π g (T x)) → T = 0

theorem disjoint_levels {m n : Parameter} (h : System m) (k : System n) (he : level m ≠ level n) :
    Disjoint h k := no_intertwiner he h.model k.model

theorem infinite_disjoint (h : ∀ m : Parameter, System m) :
    ∃ f : ℕ → Parameter, StrictMono (fun i => level (f i)) ∧
      (∀ i, (h (f i)).model.Irreducible) ∧
      ∀ i j, i ≠ j → Disjoint (h (f i)) (h (f j)) := by
  obtain ⟨f,hm,_⟩ := distinct_systems
  exact ⟨f,hm,fun _ => Level23.Adelic.Uniform.irreducible _,
    fun _ _ he => disjoint_levels _ _ (hm.injective.ne he)⟩

end
end Level23.Artin.CubicFamily
