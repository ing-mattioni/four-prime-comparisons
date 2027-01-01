module
public import Level23.SplBridgeChange
public import Level23.SplBridgeConjugate
public import Level23.SplBridgeRamification

/-! Conductors via all lower ramification groups for finite Galois
extensions of ℚ. The sum has finite support by Krull intersection. -/
@[expose] public section
open NumberField Module Level23.Artin
open scoped Classical Pointwise
namespace Level23.LineB.Corner.Piece
noncomputable section

variable {X k K : Type*} [Field k] [CharZero k] [Field K] [CharZero K]
  [Fintype X] [DecidableEq X]

section
variable {G : Type*} [Group G] {σ : G →* Equiv.Perm X}
  (P : Piece σ k) (I : Subgroup G) (a : G)

omit [CharZero k] in
theorem defect_conj : P.defect (I.map (MulAut.conj a : G →* G)) = P.defect I := by
  unfold defect
  exact congrArg (P.degree - ·) (Local.invConj P.rep I a).finrank_eq.symm

omit [CharZero k] in
theorem defect_bot : P.defect ⊥ = 0 := by
  have he : P.fixed ⊥ = ⊤ := by
    apply top_unique
    intro x _
    rintro ⟨g,hg⟩
    change P.rep g x = x
    rw [Subgroup.mem_bot.mp hg,map_one]
    rfl
  rw [defect,he,finrank_top,degree,Nat.sub_self]

end

variable {L : Type*} [Field L] [NumberField L] {σ : Gal(L/ℚ) →* Equiv.Perm X}
    (P : Piece σ k) (Q : Ideal (𝓞 L))

def swanTerm (j : ℕ) : ℚ :=
  (Nat.card (lowerRamification Q (j+1)) : ℚ) / Nat.card (Q.inertia Gal(L/ℚ)) *
    P.defect (lowerRamification Q (j+1))

def exponent : ℚ := P.defect (Q.inertia _) + ∑ᶠ j, P.swanTerm Q j

omit [CharZero k] in
theorem finite_support [Q.IsMaximal] : (Function.support (P.swanTerm Q)).Finite := by
  obtain ⟨n,h⟩ := Local.termination Q (Ideal.IsMaximal.ne_top inferInstance)
  apply (Finset.range n).finite_toSet.subset
  intro j hj
  rw [Finset.mem_coe,Finset.mem_range]
  by_contra! hle
  apply hj
  rw [swanTerm,h _ (by omega),P.defect_bot,Nat.cast_zero,mul_zero]

theorem exponent_extend (ι : k →+* K) : (P.extend ι).exponent Q = P.exponent Q := by
  simp only [exponent,swanTerm,defect_extend]

theorem exponent_complex (ι : k →+* ℂ) :
    artinExponent (P.extend ι).rep Q = P.exponent Q := by
  rw [← P.exponent_extend Q ι]
  rfl

omit [CharZero k] in
theorem exponent_conj (a : Gal(L/ℚ)) : P.exponent (a • Q) = P.exponent Q := by
  have hc (I : Subgroup Gal(L/ℚ)) :
      Nat.card (I.map (MulAut.conj a : Gal(L/ℚ) →* Gal(L/ℚ))) = Nat.card I :=
    Subgroup.card_map_of_injective (MulAut.conj a).injective
  simp only [exponent,swanTerm,lowerRamification,← smul_pow',Ideal.inertia_smul,
    defect_conj,hc]

variable [IsGalois ℚ L]

omit [CharZero k] in
theorem exponent_independent (p : Ideal ℤ) (W : Ideal (𝓞 L))
    [Q.IsMaximal] [W.IsMaximal] [Q.LiesOver p] [W.LiesOver p] :
    P.exponent Q = P.exponent W := by
  obtain ⟨a,ha⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p Q W Gal(L/ℚ)
  rw [← ha,P.exponent_conj]

theorem conductor_iff (ι : k →+* ℂ) (N : ℕ) :
    IsArtinConductor (P.extend ι).rep N ↔ N ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime] (W : Ideal (𝓞 L)) [W.IsMaximal]
        [W.LiesOver (Ideal.span {(p : ℤ)})],
        (N.factorization p : ℚ) = P.exponent W := by
  constructor
  · intro h
    exact ⟨h.1,fun p _ W _ _ => ((h.2 p W).2).trans (P.exponent_complex W ι)⟩
  intro h
  refine ⟨h.1,?_⟩
  intro p _ W hW _
  exact ⟨Local.termination W hW.ne_top,(h.2 p W).trans (P.exponent_complex W ι).symm⟩

end
end Level23.LineB.Corner.Piece
