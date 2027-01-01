module
public import Level23.HZeroContinuation
public import Level23.ConductorMatrix
public import Level23.RealStructure

/-! Local data on the finite Galois quotient of the cubic. These are
specified before any choice of automorphic representation. -/
@[expose] public section
open NumberField Complex Polynomial
open scoped ComplexConjugate
namespace Level23.Reciprocity
noncomputable section
open Artin

variable {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀]

/-- At every prime above p and every arithmetic Frobenius lift, give
coordinates on the whole inertia-fixed space with the indicated determinant. -/
def Determinants (R : Representation ℂ G V₀) (D : Factors) : Prop :=
  ∀ (p : Nat.Primes) (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p.val : ℤ)})] (g : G), IsArithFrobAt ℤ g Q →
    ∃ (d : ℕ) (T : (Fin d → ℂ) →ₗ[ℂ] V₀) (M : Matrix (Fin d) (Fin d) ℂ),
      Function.Injective T ∧
      (∀ w, (∀ t : G, t ∈ Q.inertia G → R t w = w) ↔ ∃ z, T z = w) ∧
      (∀ z, R g (T z) = T (M.mulVec z)) ∧ D.poly p = M.charpolyRev

def scaleOf (N a b : ℕ) (s : ℂ) :=
  (N : ℂ) ^ (s / 2) * (Gammaℝ s ^ a * Gammaℝ (s+1) ^ b)

structure ArtinData [FiniteDimensional ℂ V₀] (R : Representation ℂ G V₀)
    (D : Factors) (N a b : ℕ) : Prop where
  finite : Determinants R D
  conductor : IsArtinConductor R N
  arch : ∀ ι : K →ₐ[ℚ] ℂ, ∃ c : G, (∀ x, ι (c x) = conj (ι x)) ∧
    (R c).charpoly = (X-1)^a * (X+1)^b
  completion : D.scale = scaleOf N a b

def lineR : Representation ℂ G ℂ := Representation.trivial ℂ G ℂ

def lineM : Factors where
  poly _ := (1 : Matrix (Fin 1) (Fin 1) ℂ).charpolyRev
  scale := scaleOf 1 1 0

theorem line_poly (p) : lineM.poly p = 1 - X := by
  simp [lineM,Matrix.charpolyRev]

theorem line_scale (s) : lineM.scale s = Gammaℝ s := by
  simp [lineM,scaleOf]

theorem line_inertia (H : Subgroup G) : fixedDefect lineR H = 0 := by
  have h : Representation.invariants (lineR.comp H.subtype) = ⊤ := by
    refine top_unique fun w _ => ?_
    rw [Representation.mem_invariants]
    exact fun _ => rfl
  rw [fixedDefect,h,finrank_top,Nat.sub_self]

theorem line_conductor : IsArtinConductor lineR 1 := by
  refine ⟨one_ne_zero,?_⟩
  intro p hp Q hq h
  refine ⟨⟨1,higher_ramification_trivial p Q⟩,?_⟩
  simp [artinExponent,swanExponent,line_inertia]

theorem line_data : ArtinData lineR lineM 1 1 0 := by
  refine ⟨?_,line_conductor,?_,rfl⟩
  · intro p Q hq hp g _
    refine ⟨1,LinearMap.proj 0,1,?_,?_,?_,rfl⟩
    · intro f h he
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact he
    · exact fun w => ⟨fun _ => ⟨fun _ => w,rfl⟩,fun _ _ _ => rfl⟩
    · intro z
      rw [Matrix.one_mulVec]
      rfl
  · intro ι
    obtain ⟨c,hc,_⟩ := complex_place ι
    refine ⟨c,hc,?_⟩
    change (1 : Module.End ℂ ℂ).charpoly = _
    simp [LinearMap.charpoly_one]

/-- The arithmetic side allows an arbitrary choice of places, lifts and bases. -/
abbrev Models := ∀ p : Nat.Primes, LocalModel p

def planeM (A : Models) : Factors where
  poly p := (A p).mat.charpolyRev
  scale := scaleOf 23 1 1

theorem plane_poly (A : Models) (p : Nat.Primes) :
    (planeM A).poly p = (etaEuler p.val).map (Int.castRingHom ℂ) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := (A p).maximal
  let := (A p).above
  exact local_matrix_charpoly p.val (A p).place (A p).arith (A p).basisMap (A p).mat
    (A p).inj (A p).image (A p).action

theorem plane_data (A : Models) : ArtinData rho (planeM A) 23 1 1 := by
  refine ⟨?_,conductor_23,?_,rfl⟩
  · intro p Q hq hp g hg
    let : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨T,M,hi,hf,he,_⟩ := local_factor p.val Q hg
    exact ⟨_,T,M,hi,hf,he,(plane_poly A p).trans
      (local_matrix_charpoly p.val Q hg T M hi hf he).symm⟩
  · intro ι
    obtain ⟨c,hc,_,_,hp⟩ := complex_place ι
    exact ⟨c,hc,by rw [hp]; ring⟩

theorem plane_continues (A : Models) : (planeM A).Continues etaL Artin.completed := by
  refine ⟨entire_mero etaL_entire,entire_mero completed_entire,?_,?_⟩
  · intro s hs
    rw [show (planeM A).localValue s = (fun p => ((A p).denominator s)⁻¹) by
      funext p; simp only [Factors.localValue,planeM,eval_rev_det,LocalModel.denominator]]
    exact
      euler_product A hs
  · intro s hs
    rw [completed_eq_product A hs,(euler_product A hs).tprod_eq]
    simp [planeM,scaleOf,Classical.scale]

end
end Level23.Reciprocity
