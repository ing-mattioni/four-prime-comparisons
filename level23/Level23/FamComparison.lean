module
public import Level23.FamClassical
public import Level23.HZeroContinuation

/-! Compare the determinants on inertia invariants with the factors read
from the actual q-expansion and character. Use uniqueness of continuation
in meromorphic normal form. -/
@[expose] public section
open NumberField Complex UpperHalfPlane Polynomial Level23.Reciprocity
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter)

def ArtinPolynomial (p : Nat.Primes) (P : ℂ[X]) : Prop :=
  ∃ (Q : Ideal (𝓞 (L m))) (_ : Q.IsMaximal) (_ : Q.LiesOver (Ideal.span {(p.val : ℤ)}))
    (g : Gal(L m/ℚ)), IsArithFrobAt ℤ g Q ∧
    ∃ h : ∀ v ∈ fixedSpace m Q, rep m g v ∈ fixedSpace m Q,
      ((rep m g).restrict h).charpoly.reverse = P

theorem determinant_spec (p : Nat.Primes) :
    ∃ P, ArtinPolynomial m p P := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨Q,hQ,hp,g,hg⟩ := exists_prime_frob (K := L m) p.val
  obtain ⟨_,he,hs⟩ := normalized_discr m
  obtain ⟨h,hP⟩ := all_factors_explicit m he hs p.val Q hg
  exact ⟨_,Q,hQ,hp,g,hg,h,hP⟩

def galoisFactors : Factors where
  poly p := (determinant_spec m p).choose
  scale s := (↑(Real.sqrt (level m)) : ℂ) ^ s * (Gammaℝ s * Gammaℝ (s+1))

def heckeFactors : Factors where
  poly p := 1 - C ((qExpansion 1 (formFun m)).coeff p.val) * X +
    C (nebentypus (disc m) p.val) * X ^ 2
  scale s := (↑(Real.sqrt (level m)) : ℂ) ^ s * Gammaℂ s

theorem determinant_eq (p : Nat.Primes) {P : ℂ[X]} (h : ArtinPolynomial m p P) :
    P = (@explicitEuler m (disc m) p.val ⟨p.property⟩).map (Int.castRingHom ℂ) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨Q,hQ,hp,g,hg,_,rfl⟩ := h
  obtain ⟨_,he,hs⟩ := normalized_discr m
  exact (all_factors_explicit m he hs p.val Q hg).choose_spec

structure Comparison : Prop where
  determinants : ∀ p P, ArtinPolynomial m p P → P = (heckeFactors m).poly p
  finite : ∀ p, (galoisFactors m).poly p = (heckeFactors m).poly p
  infinite : ∀ s, (galoisFactors m).scale s = (heckeFactors m).scale s
  galois_cont : (galoisFactors m).Continues (ordinary m (disc m) (level m)) (complete m (disc m) (level m))
  hecke_cont : (heckeFactors m).Continues (ordinary m (disc m) (level m)) (complete m (disc m) (level m))
  equal : ∀ hg : (galoisFactors m).Valid, ∀ hh : (heckeFactors m).Valid,
    (galoisFactors m).ordinary hg = (heckeFactors m).ordinary hh ∧
    (galoisFactors m).completed hg = (heckeFactors m).completed hh ∧
    (galoisFactors m).ordinary hg = ordinary m (disc m) (level m) ∧
    (galoisFactors m).completed hg = complete m (disc m) (level m)

theorem System.comparison {m : Parameter} (h : System m) : Comparison m := by
  have hd (p : Nat.Primes) (P) (hP : ArtinPolynomial m p P) :
      P = (heckeFactors m).poly p := by
    let _ : Fact p.val.Prime := ⟨p.property⟩
    rw [determinant_eq m p hP,h.arithmetic.polynomial]
    simp only [heckeFactors,h.eigenform.coefficients]
  have hf (p) := hd p _ (determinant_spec m p).choose_spec
  have hi (s) : (galoisFactors m).scale s = (heckeFactors m).scale s := by
    simp only [galoisFactors,heckeFactors,Gammaℝ_mul_Gammaℝ_add_one]
  have hg : (galoisFactors m).Continues (ordinary m (disc m) (level m))
      (complete m (disc m) (level m)) := by
    refine ⟨entire_mero h.analytic.ordinary_holo,entire_mero h.analytic.complete_holo,
      fun s hs => ?_,h.analytic.arch⟩
    convert h.analytic.product s hs using 1
    funext p
    simp only [Factors.localValue,galoisFactors,determinant_eq m p (determinant_spec m p).choose_spec,
      Level23.Artin.CubicFamily.denom]
  have he : galoisFactors m = heckeFactors m := congrArg₂ Factors.mk (funext hf) (funext hi)
  refine ⟨hd,hf,hi,hg,he ▸ hg,fun h₁ h₂ => ?_⟩
  obtain ⟨e₁,e₂⟩ := Factors.compare _ h₁ h₂ hf hi
  obtain ⟨e₃,e₄⟩ := Factors.values _ h₁ hg
  rw [normal_entire h.analytic.ordinary_holo] at e₃
  rw [normal_entire h.analytic.complete_holo] at e₄
  exact ⟨e₁,e₂,e₃,e₄⟩

end
end Level23.Artin.CubicFamily
