module
public import Level23.GeoBridgeAnalytic

/-! A pointwise version of the projected weight interface. The hypotheses
concern one motive, one weight, and one embedding only. This file does
not import the gln release. The carrier of cusp forms and the comparison
predicates are parameters. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open NumberField Matrix IsDedekindDomain
noncomputable section
namespace Level23.LineB.Weight

abbrev Qb := AlgebraicClosure ℚ
abbrev Fld := IntermediateField ℚ Qb

structure Place (E : Type) [Field E] where
  ℓ : ℕ
  [prime : Fact ℓ.Prime]
  j : E →+* PadicAlgCl ℓ

attribute [local instance] Place.prime

structure Variety (E : Type) [Field E] where
  Coh : ∀ v : Place E, ModuleCat.{0} (PadicAlgCl v.ℓ)
  degree : ∀ v : Place E, ℤ → Submodule (PadicAlgCl v.ℓ) (Coh v)

structure Motive (F : Fld) (E : Type) [Field E] where
  X : Variety E
  m : ℤ
  π : ∀ v : Place E, X.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v
  ρ : ∀ v : Place E, Gal(Qb/F) → X.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v

variable {F : Fld} {E : Type} [Field E]

def Motive.IsPart (M : Motive F E) (v : Place E) (w : ℤ) {n : ℕ}
    (R : Gal(Qb/F) →* GL (Fin n) (PadicAlgCl v.ℓ)) : Prop :=
  ∃ j : (Fin n → PadicAlgCl v.ℓ) →ₗ[PadicAlgCl v.ℓ] M.X.Coh v,
    Function.Injective j ∧ j.range = (M.X.degree v (w - 2 * M.m)).map (M.π v) ∧
    ∀ g x, j ((R g).val *ᵥ x) = M.ρ v g (j x)

def IsIrreducible {G K : Type} [Group G] [Field K] {n : ℕ}
    (R : G →* GL (Fin n) K) : Prop :=
  0 < n ∧ ∀ W : Submodule K (Fin n → K),
    (∀ g, ∀ x ∈ W, (R g).val *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤

class Forms where
  Carrier : Fld → ℕ → Type
  unitarity : ∀ {k n}, Carrier k n → Prop
  twist : ∀ {k n}, ℂ → Carrier k n → Carrier k n

variable [Forms]
structure Cusp (k : Fld) (n : ℕ) where
  datum : Forms.Carrier k n
def Cusp.Unitary {n : ℕ} (a : Cusp F n) := Forms.unitarity a.datum
structure CF (k : Fld) where
  rk : ℕ
  positive : 0 < rk
  f : Cusp k rk
def normTwist (z : ℂ) (π : CF F) : CF F := ⟨π.rk, π.positive, ⟨Forms.twist z π.f.datum⟩⟩
def twist (A : Multiset (CF F)) (w : ℤ) := A.map (normTwist ((w : ℂ) / 2))
def IsUnitary (A : Multiset (CF F)) := ∀ π ∈ A, π.f.Unitary

abbrev Pl (k : Fld) [NumberField k] := HeightOneSpectrum (𝓞 k)
structure LocalFactors (k : Fld) [NumberField k] where
  linv : Pl k → ℂ → ℂ
  gamma : ℤ → ℂ → ℂ

class Data [Forms] where
  localLFactorInv : ∀ {k : Fld} [NumberField k], Multiset (CF k) → Pl k → ℂ → ℂ
  inverseArchimedeanLFactor : ∀ {k : Fld}, Multiset (CF k) → ℂ → ℂ
  shifts : ∀ {k : Fld}, Multiset (CF k) → Multiset ℂ
  poles : ∀ {k : Fld}, Multiset (CF k) → Multiset ℝ
  IsSerreFactors : ∀ {k : Fld} [NumberField k] {ℓ n : ℕ} [Fact ℓ.Prime],
    (PadicAlgCl ℓ ≃+* ℂ) → (Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) → LocalFactors k → ℤ → Prop
  HasArtinConductor : ∀ {k : Fld} {ℓ n : ℕ} [Fact ℓ.Prime],
    (PadicAlgCl ℓ ≃+* ℂ) → (Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) → ℝ → Prop

open Data
variable [NumberField F] [Data]

structure IsCompleted (D : LocalFactors F) (w : ℤ) (T : Multiset ℝ)
    (N : ℝ) (η : ℂ) (Λ : ℂ → ℂ) : Prop where
  completes : ∃ μ : Multiset ℂ,
    (∀ z, (μ.map fun x => Complex.Gammaℝ (z+x)).prod = D.gamma w (z + w / 2)) ∧
    Completed (fun p z => D.linv p (z + w / 2)) μ T N η (fun z => Λ (z + w / 2))

structure IsLFunction (w : ℤ) (A : Multiset (CF F)) (D : LocalFactors F) (t : ℕ) : Prop where
  automorphic : D.linv = localLFactorInv A
  completed : ∃ N η Λ, IsCompleted D w (Multiset.replicate t 0) N η Λ
  growth : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
    HasProd (fun p => (D.linv p s)⁻¹) (L s / (s - w / 2 - 1) ^ t)

structure IsExact {ℓ n : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
    (R : Gal(Qb/F) →* GL (Fin n) (PadicAlgCl ℓ)) (A : Multiset (CF F)) (w : ℤ) : Prop where
  rank : (A.map CF.rk).sum = n
  tempered : IsUnitary (twist A w)

structure IsGaloisSide {ℓ n : ℕ} [Fact ℓ.Prime] (w : ℤ) (A : Multiset (CF F))
    (D : LocalFactors F) (t : ℕ) (σ : PadicAlgCl ℓ ≃+* ℂ)
    (R : Gal(Qb/F) →* GL (Fin n) (PadicAlgCl ℓ)) : Prop where
  compatible : IsExact σ R A w
  cuspidal : A.card = 1 ↔ IsIrreducible R
  factors : IsSerreFactors σ R D w
  conductor (N η Λ) : IsCompleted D w (Multiset.replicate t 0) N η Λ → HasArtinConductor σ R N


/-- Comparison data for a particular weight and embedding. This imposes no
simplicity hypothesis and does not posit a theorem for every mock motive. -/
structure Comparison (M : Motive F E) (w : ℤ) (τ : E →+* ℂ) (A : Multiset (CF F))
    (n : ℕ) (D : LocalFactors F) (t : ℕ) : Prop where
  analytic : IsLFunction w A D t
  parts : ∀ v : Place E,
    ∀ (σ : PadicAlgCl v.ℓ ≃+* ℂ) R,
      (∀ a, σ (v.j a) = τ a) → M.IsPart v w (n := n) R → IsGaloisSide w A D t σ R
  shift : ∀ p z, localLFactorInv (twist A w) p z = localLFactorInv A p (z + w / 2)
  pole : ∀ N η Λ, IsCompleted D w (Multiset.replicate t 0) N η Λ →
    Multiset.replicate t 0 = poles (twist A w)
  arch : IsUnitary (twist A w) →
    (∀ s, ((shifts (twist A w)).map fun x => (Complex.Gammaℝ (s + x))⁻¹).prod =
      inverseArchimedeanLFactor (twist A w) s) ∧
    ∀ μ T N η Λ, Completed (localLFactorInv (twist A w)) μ T N η Λ →
      μ = shifts (twist A w)

/-- One common unitary constituent, including a nonvacuous meromorphic
identity for each of the ordinary and completed functions. -/
def Common (M : Motive F E) (w : ℤ) (τ : E →+* ℂ) (A : Multiset (CF F))
    (n : ℕ) (D : LocalFactors F) (t : ℕ) : Prop :=
  ∃ (π : CF F) (N : ℝ) (η : ℂ) (L Λ : ℂ → ℂ),
    twist A w = {π} ∧ π.f.Unitary ∧ π.rk = n ∧
    poles {π} = Multiset.replicate t 0 ∧
    (∀ s, (∀ p, D.linv p s = localLFactorInv {π} p (s - w / 2)) ∧
      (D.gamma w s)⁻¹ = inverseArchimedeanLFactor {π} (s - w / 2)) ∧
    Differentiable ℂ L ∧
    (∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
      HasProd (fun p => (D.linv p s)⁻¹) (L s / (s - w / 2 - 1) ^ t)) ∧
    IsCompleted D w (Multiset.replicate t 0) N η Λ ∧
    (∃ g G, UnitaryL (localLFactorInv {π}) (shifts {π}) N g G) ∧
    (∀ g G, UnitaryL (localLFactorInv {π}) (shifts {π}) N g G → ExactShift w t L Λ g G) ∧
    ∀ v : Place E, (∃ R, M.IsPart v w (n := n) R) ∧
      ∀ (σ : PadicAlgCl v.ℓ ≃+* ℂ) (R : Gal(Qb/F) →* GL (Fin n) (PadicAlgCl v.ℓ)),
      (∀ a, σ (v.j a) = τ a) → M.IsPart v w R →
      IsIrreducible R ∧ IsSerreFactors σ R D w ∧ HasArtinConductor σ R N

variable {M : Motive F E} {w : ℤ} {τ : E →+* ℂ} {A : Multiset (CF F)}
    {n : ℕ} {D : LocalFactors F} {t : ℕ}

theorem extract (H : Comparison M w τ A n D t)
    (models : ∀ v : Place E, ∃ R, M.IsPart v w (n := n) R)
    (v : Place E) (σ : PadicAlgCl v.ℓ ≃+* ℂ)
    (e : ∀ a, σ (v.j a) = τ a)
    (hs : SimplePart (M.ρ v) ((M.X.degree v (w - 2 * M.m)).map (M.π v))) :
    Common M w τ A n D t := by
  obtain ⟨R,hR⟩ := models v
  have gs := H.parts v σ R e hR
  obtain ⟨j,hj,hr,he⟩ := hR
  have irr : IsIrreducible R := irreducible_of_part hs R j hj hr he
  obtain ⟨N,η,Λ,comp⟩ := H.analytic.completed
  obtain ⟨L,hL,hp⟩ := H.analytic.growth
  have hu := gs.compatible.tempered
  have rn := H.arch hu
  obtain ⟨π,hπ,huπ,hrk,ht,hf,hp',hΛ⟩ :=
    reciprocity_of_data (C := CF F) (P := Pl F) hs R j hj hr he
      CF.rk (normTwist ((w : ℂ) / 2)) (fun π => π.f.Unitary)
      localLFactorInv inverseArchimedeanLFactor poles shifts A w
      gs.cuspidal (fun _ => rfl) gs.compatible.rank hu
      D.linv (D.gamma w) H.analytic.automorphic H.shift t N η Λ L
      (H.pole _ _ _ comp) hp comp.completes rn.1 (fun μ h => rn.2 μ _ _ _ _ h)
  rw [ht] at hΛ
  obtain ⟨hex,hall⟩ := from_entire_numerators w hL hp' hΛ
  refine ⟨π,N,η,L,Λ,hπ,huπ,hrk,ht,hf,hL,hp,comp,hex,hall,?_⟩
  intro v'
  refine ⟨models v',?_⟩
  intro σ' R' e' hR'
  have gs' := H.parts v' σ' R' e' hR'
  exact ⟨gs'.cuspidal.mp (gs.cuspidal.mpr irr),gs'.factors,gs'.conductor N η Λ comp⟩

end Level23.LineB.Weight
end
