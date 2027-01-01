module
public import Level23.GeoTransport
public import Level23.GeoFactors

/-! Conductors, parity and all arithmetic Frobenius lifts on both
constituents of the cubic permutation representation. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical ComplexConjugate
namespace Level23.Artin.CubicFamily.Geom
noncomputable section
open Reciprocity

variable (m : Parameter)

def trivialQuotient : Representation ℂ Gal(L m/ℚ) ℂ :=
  Representation.trivial ℂ Gal(L m/ℚ) ℂ

theorem conjugation_exists (ι : L m →ₐ[ℚ] ℂ) :
    ∃ c : Gal(L m/ℚ), ∀ x, ι (c x) = conj (ι x) := by
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    ι.toRingHom (ComplexEmbedding.conjugate ι.toRingHom) (RingHom.ext_rat _ _)
  exact ⟨σ.symm, fun x => DFunLike.congr_fun hσ x⟩

theorem all_fixed (H : Subgroup Gal(L m/ℚ)) : LocalFixed (trivialQuotient m) H = ⊤ := by
  refine top_unique fun w _ => ?_
  rw [Representation.mem_invariants]
  exact fun _ => rfl

theorem line_defect (H : Subgroup Gal(L m/ℚ)) : fixedDefect (trivialQuotient m) H = 0 := by
  unfold fixedDefect
  rw [show Representation.invariants ((trivialQuotient m).comp H.subtype) = ⊤ from all_fixed m H,
    finrank_top,Nat.sub_self]

theorem arithmetic_line : ArithmeticData (trivialQuotient m) lineM 1 1 0 := by
  refine ⟨?_,⟨one_ne_zero,?_⟩,?_,rfl⟩
  · intro p Q hq hp g _
    have hr : Module.finrank ℂ (LocalFixed (trivialQuotient m) (Q.inertia _)) = 1 := by
      rw [all_fixed,finrank_top,Module.finrank_self]
    let h : ∀ x ∈ LocalFixed (trivialQuotient m) (Q.inertia _),
        trivialQuotient m g x ∈ LocalFixed (trivialQuotient m) (Q.inertia _) := fun _ hx => hx
    have hh : ((trivialQuotient m) g).restrict h = 1 := by
      apply LinearMap.ext
      intro x
      rfl
    refine ⟨h,?_⟩
    rw [hh,LinearMap.charpoly_one,hr,pow_one,line_poly]
    simpa [Matrix.charpoly_one,Matrix.charpolyRev] using
      (Matrix.reverse_charpoly (1 : Matrix (Fin 1) (Fin 1) ℂ))
  · intro p hp Q hq hQ
    refine ⟨((Lattice.conductor_discr m).2 p Q).1,?_⟩
    simp [artinExponent,swanExponent,line_defect]
  intro ι
  obtain ⟨c,hc⟩ := conjugation_exists m ι
  refine ⟨c,hc,?_⟩
  change (1 : Module.End ℂ ℂ).charpoly = _
  simp [LinearMap.charpoly_one]

theorem normalize_level (s : ℂ) :
    (level m : ℂ) ^ (s / 2) = (↑(Real.sqrt (level m)) : ℂ) ^ s := by
  have hp := level_pos m
  have hs : (↑(Real.sqrt (level m)) : ℂ) ^ 2 = level m := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (level m))
  have he : Complex.log (level m : ℂ) = 2 * Complex.log (↑(Real.sqrt (level m)) : ℂ) := by
    calc
      _ = Complex.log (↑(Real.sqrt (level m)) * ↑(Real.sqrt (level m)) : ℂ) := by rw [← sq,hs]
      _ = _ := by
        rw [Complex.log_mul_ofReal _ (by positivity) _ (by simp [hp.ne']),Complex.ofReal_log (by positivity)]
        ring
  have h₁ : (level m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h₂ : (↑(Real.sqrt (level m)) : ℂ) ≠ 0 := by simp [hp.ne']
  rw [Complex.cpow_def_of_ne_zero h₁,Complex.cpow_def_of_ne_zero h₂,he]
  congr 1
  ring

theorem arithmetic_plane : ArithmeticData (rep m) (galoisFactors m) (level m) 1 1 := by
  refine ⟨?_,Lattice.conductor_discr m,?_,?_⟩
  · intro p Q hq hp g hg
    let _ : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨a,he,hs⟩ := normalized_discr m
    obtain ⟨hi,hp⟩ := all_factors_explicit m he hs p.val Q hg
    exact ⟨hi,hp.trans (determinant_eq m p (determinant_spec m p).choose_spec).symm⟩
  · intro ι
    obtain ⟨c,hc⟩ := conjugation_exists m ι
    exact ⟨c,hc,by rw [pow_one,pow_one]; exact conjugation_polynomial m ι.toRingHom c hc⟩
  funext s
  simp only [scaleOf,pow_one,normalize_level,galoisFactors]

end
end Level23.Artin.CubicFamily.Geom
