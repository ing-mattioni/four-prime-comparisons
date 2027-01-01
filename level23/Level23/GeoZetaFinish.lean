module
public import Level23.GeoPrimeMain
public import Level23.GeoZetaField

/-! No transfer or automorphy hypothesis is needed to count ideals.
The analytic statements below use the ordinary theta system. -/
@[expose] public section
open NumberField
namespace Level23.Artin.CubicFamily
noncomputable section

theorem cubic_factors (m : Parameter) : CubicIdealFactors m :=
  fun p _ => cubic_ideal_factor m p

theorem cubic_ideal_count (m : Parameter) (n : ℕ) (hn : 0 < n) :
    (Nat.card {I : Ideal (𝓞 (Geom.F m)) // Ideal.absNorm I = n} : ℤ) =
      ∑ d ∈ n.divisors, fourier m (disc m) d :=
  (cubic_factors m).ideal_count n hn

theorem System.cubicZeta {m : Parameter} (h : System m) : CubicZeta m :=
  h.cubicZeta_of_local (cubic_factors m)

theorem System.dedekind_factorization {m : Parameter} (h : System m) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (Geom.F m) s = riemannZeta s * ordinary m (disc m) (level m) s ∧
    fieldCompleted m s = dedekindScale (Geom.F m) s * dedekindZeta (Geom.F m) s :=
  ⟨h.cubicZeta.factorization s hs,h.cubicZeta.completed_ideals hs⟩

end
end Level23.Artin.CubicFamily
