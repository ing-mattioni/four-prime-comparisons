module
public import Level23.GeoPrimeTower

/-! The three embeddings put the same splitting field over the cubic
field in three different ways. A fixed letter gives a residue degree
one prime. A moved letter gives a larger residue degree in the
unramified case or ramification index two for reflection inertia. -/
@[expose] public section
open NumberField Ideal Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily.Prime
noncomputable section

variable (m : Parameter)

def place (i : Fin 3) : Geom.F m →ₐ[ℚ] L m :=
  AdjoinRoot.liftAlgHom (poly m) (Algebra.ofId ℚ (L m)) (labels m i) (by
    change aeval (labels m i : L m) (poly m) = 0
    simpa [poly] using equation m i)

theorem place_root (i : Fin 3) :
    place m i (AdjoinRoot.root (poly m)) = labels m i := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem fixes_iff (i : Fin 3) (g : Gal(L m/ℚ)) :
    (∀ x, g (place m i x) = place m i x) ↔ action m g i = i := by
  have he : g (labels m i) = (labels m (action m g i) : L m) :=
    congrArg (fun x : 𝓞 (L m) => (x : L m)) (r_action m g i).symm
  constructor
  · intro h
    apply (labels m).injective
    apply Subtype.ext
    have hr := h (AdjoinRoot.root (poly m))
    rwa [place_root,he] at hr
  intro hi x
  have h : g.toAlgHom.comp (place m i) = place m i := by
    apply AdjoinRoot.algHom_ext
    change g (place m i (AdjoinRoot.root (poly m))) = place m i (AdjoinRoot.root (poly m))
    rw [place_root]
    exact he.trans (by rw [hi])
  exact DFunLike.congr_fun h x

variable (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : Gal(L m/ℚ)}

theorem letter_prime (h : Q.inertia Gal(L m/ℚ) = ⊥) (hg : IsArithFrobAt ℤ g Q)
    (i : Fin 3) : ∃ I ∈ IdealSieve.above (Geom.F m) p, I.ramificationIdx ℤ = 1 ∧
      (I.inertiaDeg ℤ = 1 ↔ action m g i = i) := by
  let _ := (place m i).toAlgebra
  let I := Q.under (𝓞 (Geom.F m))
  have hi : I ∈ IdealSieve.above (Geom.F m) p := under_above _ p Q
  refine ⟨I,hi,unramified_below Q h,?_⟩
  rw [← fixes_iff]
  exact ⟨fixes_of_degree_one p hi Q h hg,degree_one_of_fixes p hi Q hg⟩

theorem ramified_prime (h : Q.inertia Gal(L m/ℚ) ≠ ⊥) :
    ∃ I ∈ IdealSieve.above (Geom.F m) p, I.ramificationIdx ℤ = 2 := by
  have hc := ((datum m).reflection _ (inertia_common_label m Q) h).1
  rw [Ne,Subgroup.eq_bot_iff_forall] at h
  push Not at h
  obtain ⟨g,hg,hne⟩ := h
  have hn : ¬ ∀ i, action m g i = i :=
    fun ht => hne (action_injective m ((Equiv.ext ht).trans (map_one _).symm))
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have he := mt (fixes_iff m i g).mp hi
  push Not at he
  obtain ⟨x,hx⟩ := he
  let _ := (place m i).toAlgebra
  exact ⟨_,under_above (Geom.F m) p Q,ramified_below (F := Geom.F m) Q hc hg (x := x) hx⟩

theorem prime_letter {I : Ideal (𝓞 (Geom.F m))} (hi : I ∈ IdealSieve.above (Geom.F m) p) :
    ∃ R : Ideal (𝓞 (L m)), R.IsMaximal ∧ R.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ∃ s : Gal(L m/ℚ), IsArithFrobAt ℤ s R ∧
        (R.inertia Gal(L m/ℚ) = ⊥ → I.ramificationIdx ℤ = 1 ∧
          (I.inertiaDeg ℤ = 1 ↔ action m s 0 = 0)) := by
  let _ := (place m 0).toAlgebra
  obtain ⟨R,hR,hr,hP⟩ := lift_prime (L m) p hi
  have : Finite ((𝓞 (L m)) ⧸ R) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.IsMaximal.ne_bot_of_isIntegral_int R)
  obtain ⟨s,hs⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L m/ℚ) R
  refine ⟨R,hR,hP,s,hs,fun h => ⟨unramified_below R h,?_⟩⟩
  rw [← fixes_iff]
  exact ⟨fixes_of_degree_one p hi R h hs,degree_one_of_fixes p hi R hs⟩

end
end Level23.Artin.CubicFamily.Prime
