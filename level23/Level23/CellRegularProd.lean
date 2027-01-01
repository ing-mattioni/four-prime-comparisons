module
public import Level23.CellTransport
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Binary direct sums with possibly different underlying spaces.
Compute the Frobenius determinant on the actual invariant subspace of
the product by conjugating it to a block diagonal endomorphism. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split ArtinExtension Reciprocity LineB LineB.Tate

namespace Binary
variable {G k U W : Type} [Group G] [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] (R : Representation k G U) (S : Representation k G W)
    (I : Subgroup G)

theorem mem (x : U × W) :
    x ∈ Local.inv (R.prod S) I ↔ x.1 ∈ Local.inv R I ∧ x.2 ∈ Local.inv S I := by
  constructor
  · intro hx
    exact ⟨fun g => congrArg Prod.fst (hx g),fun g => congrArg Prod.snd (hx g)⟩
  rintro ⟨h₁,h₂⟩ g
  exact Prod.ext (h₁ g) (h₂ g)

def invariants : Local.inv (R.prod S) I ≃ₗ[k] (Local.inv R I × Local.inv S I) where
  toFun x := (⟨x.val.1,((mem R S I x.val).mp x.property).1⟩,
              ⟨x.val.2,((mem R S I x.val).mp x.property).2⟩)
  invFun x := ⟨(x.1.val,x.2.val),(mem R S I _).mpr ⟨x.1.property,x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem factor [FiniteDimensional k U] [FiniteDimensional k W] (g : G)
    (hu : ∀ x ∈ Local.inv R I, R g x ∈ Local.inv R I)
    (hw : ∀ x ∈ Local.inv S I, S g x ∈ Local.inv S I) :
    ∃ hp : ∀ x ∈ Local.inv (R.prod S) I, R.prod S g x ∈ Local.inv (R.prod S) I,
      Local.factor (R.prod S) I g hp = Local.factor R I g hu * Local.factor S I g hw := by
  have hp : ∀ x ∈ Local.inv (R.prod S) I, R.prod S g x ∈ Local.inv (R.prod S) I := by
    intro x hx
    obtain ⟨hu',hw'⟩ := (mem R S I _).mp hx
    exact (mem R S I _).mpr ⟨hu x.1 hu',hw x.2 hw'⟩
  refine ⟨hp,?_⟩
  have he : (invariants R S I).conj ((R.prod S g).restrict hp) =
      ((R g).restrict hu).prodMap ((S g).restrict hw) := by
    apply LinearMap.ext
    intro x
    rfl
  rw [Local.factor,← (invariants R S I).charpoly_conj,he,LinearMap.charpoly_prodMap,
    reverse_mul_of_domain]
  rfl

end Binary

variable {k U W : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] {R : Representation k Absolute U} {S : Representation k Absolute W}

def cyclotomic_equiv (e : R.Equiv S) (ℓ j : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k) :
    (cyclotomic R ℓ j i).Equiv (cyclotomic S ℓ j i) := by
  refine .mk e.toLinearEquiv (fun g => ?_)
  apply LinearMap.ext
  intro x
  change e.toLinearEquiv (power ℓ j i g • R g x) = power ℓ j i g • S g (e.toLinearEquiv x)
  rw [map_smul]
  exact congrArg (power ℓ j i g • ·) (Transport.exchange e g x)

theorem cyclotomic_prod (R : Representation k Absolute U) (S : Representation k Absolute W)
    (ℓ j : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k) :
    cyclotomic (R.prod S) ℓ j i = (cyclotomic R ℓ j i).prod (cyclotomic S ℓ j i) := by
  apply MonoidHom.ext
  intro g
  exact LinearMap.ext fun _ => rfl

variable [FiniteDimensional k U] [FiniteDimensional k W]
    {A B D : Factors} {σ : k →+* ℂ} {ℓ : ℕ}

theorem local_transport (e : R.Equiv S) (hs : LocalMatch S σ ℓ D) : LocalMatch R σ ℓ D := by
  intro p hne Q hQ hp
  obtain ⟨hex,hf⟩ := hs p hne Q
  refine ⟨hex,?_⟩
  intro g hg
  obtain ⟨ht,he⟩ := hf g hg
  refine ⟨Transport.stability e _ _ ht,?_⟩
  rw [Local.factor,Transport.restricted e _ _ ht]
  exact he

theorem local_prod (ha : LocalMatch R σ ℓ A) (hb : LocalMatch S σ ℓ B)
    (hd : ∀ p, D.poly p = A.poly p * B.poly p) : LocalMatch (R.prod S) σ ℓ D := by
  intro p hne Q hQ hp
  obtain ⟨hex,hf⟩ := ha p hne Q
  refine ⟨hex,?_⟩
  intro g hg
  obtain ⟨hu,he⟩ := hf g hg
  obtain ⟨hw,he'⟩ := (hb p hne Q).2 g hg
  obtain ⟨ht,ht'⟩ := Binary.factor R S _ g hu hw
  exact ⟨ht,by rw [ht',Polynomial.map_mul,he,he',hd]⟩

end
end Level23.Cell
