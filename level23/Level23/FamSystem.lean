module
public import Level23.FamModular
public import Level23.FamGeomAll
public import Level23.FamThetaLawGammaZero
public import Level23.HZeroTheorem
public import Level23.RationalTransfer

/-! The common Euler system. The arithmetic input here is exactly
Frobenius compatibility of an ordinary ideal-class character.
The separate class-field-theory module constructs it for every m. -/
@[expose] public section
open NumberField UpperHalfPlane CongruenceSubgroup Representation Level23.Monomial
open scoped MatrixGroups ModularForm Classical
namespace Level23.Artin.CubicFamily
noncomputable section

def disc (m : Parameter) := NumberField.discr (E m)
def level (m : Parameter) := (disc m).natAbs
def formFun (m : Parameter) := theta m (disc m)

theorem normalized_discr (m : Parameter) :
    ∃ a : ℤ, a ^ 2 * disc m = Δ m ∧ Squarefree (disc m) := by
  obtain ⟨a,D,he,hs,_⟩ := conductor_all m
  rw [disc,Lattice.discriminant_eq m he hs]
  exact ⟨a,he,hs⟩

theorem level_pos (m : Parameter) : 0 < level m :=
  Nat.pos_of_ne_zero (Lattice.conductor_discr m).1

theorem levels_unbounded (B : ℕ) : ∃ m : Parameter, B < level m := by
  obtain ⟨m,N,_,h,hB⟩ := unbounded_conductors B
  rw [h.unique (Lattice.conductor_discr m)] at hB
  exact ⟨m,hB⟩

def HasClassTransfer (m : Parameter) : Prop :=
  ∃ ψ : (E m).fixingSubgroup →* ℂ, orderOf ψ = 3 ∧
    Nonempty ((ind (E m).fixingSubgroup.subtype (line ψ)).Equiv (rep m)) ∧
    ∃ c : ClassGroup (𝓞 (E m)) →* ℂ, FrobValues m ψ c

/-- All Euler polynomials, with either orientation of the cubic character.
The ideal sums give the common integral coefficients for every n. -/
structure Arithmetic (m : Parameter) : Prop where
  scheme : Geom.IsCubicScheme m
  realizations : Geom.AllRealizations m
  induced : OddInduced m
  conductor : IsArtinConductor (rep m) (level m)
  class_character : ∃ (ψ : (E m).fixingSubgroup →* ℂ) (c : ClassGroup (𝓞 (E m)) →* ℂ),
    orderOf ψ = 3 ∧ Nonempty ((ind (E m).fixingSubgroup.subtype (line ψ)).Equiv (rep m)) ∧
    FrobValues m ψ c ∧ (∀ b, FrobValues m ψ b → b = c) ∧ orderOf c = 3 ∧
    orderOf (Idelic.classCharacter (E m) c) = 3 ∧
    Idelic.Unramified _ (Idelic.classCharacter (E m) c) ∧
    LocalEquality m (disc m) c ∧ LocalEquality m (disc m) (c ^ 2) ∧
    ∀ n : ℕ, thetaCoeff c n = (fourier m (disc m) n : ℂ) ∧
      thetaCoeff (c^2) n = (fourier m (disc m) n : ℂ)
  local_artin : ∀ p : ℕ, ∀ [Fact p.Prime],
    ∀ Q : Ideal (𝓞 (L m)), ∀ [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p:ℤ)})],
      ∀ g : Gal(L m/ℚ), IsArithFrobAt ℤ g Q → HasEuler m Q g (explicitEuler m (disc m) p)
  quadratic : (nebentypus (disc m)).IsPrimitive ∧ (nebentypus (disc m)).IsQuadratic ∧
    (nebentypus (disc m)).Odd
  polynomial : ∀ p : ℕ, ∀ [Fact p.Prime],
    (explicitEuler m (disc m) p).map (Int.castRingHom ℂ) =
      1 - Polynomial.C (fourier m (disc m) p : ℂ) * Polynomial.X +
        Polynomial.C (nebentypus (disc m) p) * Polynomial.X ^ 2
  bound : ∀ n : ℕ, |fourier m (disc m) n| ≤ (n.divisors.card : ℤ)

structure AnalyticSystem (m : Parameter) : Prop where
  inversion : Inverts m (disc m) (level m)
  ordinary_holo : Differentiable ℂ (ordinary m (disc m) (level m))
  complete_holo : Differentiable ℂ (complete m (disc m) (level m))
  reflection : ∀ s, complete m (disc m) (level m) (1-s) = complete m (disc m) (level m) s
  series : ∀ s : ℂ, 1 < s.re →
    LSeriesHasSum (fun n => (fourier m (disc m) n : ℂ)) s (ordinary m (disc m) (level m) s)
  product : ∀ s : ℂ, 1 < s.re →
    HasProd (fun p : Nat.Primes => (denom m (disc m) p ((p.val:ℂ)^(-s)))⁻¹)
      (ordinary m (disc m) (level m) s)
  arch : ∀ s : ℂ, 1 < s.re →
    complete m (disc m) (level m) s =
      (↑(Real.sqrt (level m)) : ℂ) ^ s * (Complex.Gammaℝ s * Complex.Gammaℝ (s+1)) *
        ordinary m (disc m) (level m) s

structure System (m : Parameter) : Prop where
  arithmetic : Arithmetic m
  analytic : AnalyticSystem m
  transformation : Cusp.Law (level m) (formFun m)
  bounded : ∀ γ : SL(2,ℤ), IsBoundedAtImInfty (formFun m ∣[(1:ℤ)] γ)

variable {m : Parameter}

theorem system_of_transfer (h : HasClassTransfer m) : System m := by
  obtain ⟨a,he,hs⟩ := normalized_discr m
  obtain ⟨ψ,hψ,hi,c,hc⟩ := h
  have hn : 0 < (level m : ℝ) := by exact_mod_cast level_pos m
  have h1 : LocalEquality m (disc m) c := fun p _ => class_euler_explicit m he hs hψ hc p
  have h2 : LocalEquality m (disc m) (c^2) := fun p _ => hc.opposite_polynomial hψ he hs p
  have hx := hc.nontrivial hψ
  obtain ⟨l⟩ := family_lattices m he hs
  have hl := l.law (level_pos m) hx h1 (fun d =>
    (l.form d).theta_gamma0 (level_mod_eight m he) (Int.squarefree_natAbs.mpr hs))
  have hb := Cusp.bounded_slash (level_pos m) hl.gamma1 (l.theta_bound c hn hx h1)
  have hv := family_inversion m he hs hx h1
  refine ⟨⟨Geom.scheme m, Geom.realizations m,oddInduced m,Lattice.conductor_discr m,
    ⟨ψ,c,hψ,hi,hc,fun _ h => h.unique hc,hc.order hψ,hc.idelic_order hψ,
      Idelic.unramified _ c,h1,h2,fun n =>
        ⟨theta_coefficients m _ h1 n, theta_coefficients m _ h2 n⟩⟩,
    fun p _ Q _ _ _ hg => all_factors_explicit m he hs p Q hg,
    ⟨nebentypus_primitive m he hs,nebentypus_quadratic (negative_factor m he),
      nebentypus_odd m he⟩,?_,estimate m _⟩,
    ⟨hv,ordinary_entire hn hv,complete_entire hn hv,reflection hn hv,?_,
      fun _ h => ordinary_product m _ hn h,?_⟩,hl,hb⟩
  · intro p hp
    rw [euler_formula,nebentypus_prime m he]
    simp
  · intro s h
    rw [ordinary_series m _ hn h]
    exact (series_summable m _ h).LSeriesHasSum
  · intro s h
    rw [ordinary_series m _ hn h,complete_series m _ hn h]

end
end Level23.Artin.CubicFamily
