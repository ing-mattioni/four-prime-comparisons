module
public import Level23.OddFamily
public import Level23.MonomialEuler

/-!
# The analytic statement in coordinates

This module states the analytic input independently of any external namespace.
The checked proof of the input is in research/HeckeArtin.lean. In the open
strip the assertion allows poles on the critical line.
-/
@[expose] public section
open NumberField IsDedekindDomain Representation
open scoped Classical
namespace Level23.Transfer
noncomputable section

abbrev Places (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

variable {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F] {V : Type} [AddCommGroup V] [Module ℂ V]

def Continuation (D : Places K → ℂ → ℂ) : Prop :=
  ∀ S : Finset (Places K), ∃ L : ℂ → ℂ, MeromorphicNFOn L Set.univ ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v => if v ∈ S then 1 else (D v s)⁻¹) (L s)) ∧
    (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1/2 → AnalyticAt ℂ L s ∧ L s ≠ 0)

def LocalData (ρ : Representation ℂ Gal(F/K) V) (D : Places K → ℂ → ℂ) : Prop :=
  (∀ v : Places K, ∃ w : Places F, w.asIdeal.LiesOver v.asIdeal) ∧
  (∀ w : Places F, ∃ g : Gal(F/K), IsArithFrobAt (𝓞 K) g w.asIdeal) ∧
  ∀ (v : Places K) (w : Places F), w.asIdeal.LiesOver v.asIdeal →
    ∀ g : Gal(F/K), IsArithFrobAt (𝓞 K) g w.asIdeal →
      ∃ h : ∀ x ∈ LocalInduction.fixed ρ (w.asIdeal.inertia Gal(F/K)),
          ρ g x ∈ LocalInduction.fixed ρ (w.asIdeal.inertia Gal(F/K)),
        ∀ s : ℂ, D v s = LinearMap.det
          (1 - (v.asIdeal.absNorm : ℂ) ^ (-s) • (ρ g).restrict h)

def Analytic (ρ : Representation ℂ Gal(F/K) V) : Prop :=
  ∃ D, LocalData ρ D ∧ Continuation D

variable {ι : Type} [Fintype ι] {H : Subgroup Gal(F/K)}
  (C : Monomial.Chart H ι) (χ : H →* ℂ)

def Explicit : Prop :=
  ∃ D : Places K → ℂ → ℂ, Continuation D ∧
    (∀ v : Places K, ∃ w : Places F, w.asIdeal.LiesOver v.asIdeal) ∧
    (∀ w : Places F, ∃ g : Gal(F/K), IsArithFrobAt (𝓞 K) g w.asIdeal) ∧
    ∀ (v : Places K) (w : Places F), w.asIdeal.LiesOver v.asIdeal →
      ∀ g : Gal(F/K), IsArithFrobAt (𝓞 K) g w.asIdeal →
        ∀ s : ℂ, D v s = Matrix.det (1 - (v.asIdeal.absNorm : ℂ) ^ (-s) •
          C.localMatrix χ (w.asIdeal.inertia Gal(F/K)) g)

theorem explicit_of_analytic (ha : Analytic (C.model χ)) : Explicit C χ := by
  obtain ⟨D,⟨hw,hg,hf⟩,hL⟩ := ha
  refine ⟨D,hL,hw,hg,?_⟩
  intro v w hv g h s
  obtain ⟨h', he⟩ := hf v w hv g h
  rw [he, LocalInduction.det_restrict, ← LinearMap.det_toMatrix (Pi.basisFun ℂ ι),
    map_sub, LinearMap.toMatrix_one, map_smul, C.toMatrix_avg]

end
end Level23.Transfer
