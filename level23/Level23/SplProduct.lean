module
public import Level23.SplPartner
public import Level23.SplZeta

/-! Dedekind zeta as the product of the three actual automorphic factors
with multiplicities one, one and two. -/
@[expose] public section
open NumberField Filter Topology
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Reciprocity Adelic.Uniform
variable {m : Parameter} (h : System m) (J : Inducing h.datum)

def unit (m : Parameter) : Partner m := .inherited .trivial
def central : Partner m := .quadratic h
def standardModel : Partner m := .inherited (.plane h J)

theorem product_finite (p : Nat.Primes) : (splittingFactors m).poly p =
    ((unit m).factors.poly p * (central h).factors.poly p) *
      (standardModel h J).factors.poly p ^ 2 := by
  rw [splitting_poly]
  simp only [unit,central,standardModel,Partner.factors,
    omega_factors,Geom.Packet.factors,← h.artin_factors J]
  rw [one_poly]

theorem product_infinite (s : ℂ) : (splittingFactors m).scale s =
    ((unit m).factors.scale s * (central h).factors.scale s) *
      (standardModel h J).factors.scale s ^ 2 := by
  rw [splitting_arch]
  simp only [unit,central,standardModel,Partner.factors,
    omega_factors,Geom.Packet.factors,← h.artin_factors J]
  exact congrArg (fun z => z * (signFactors m).scale s * (galoisFactors m).scale s ^ 2)
    (line_scale s)

theorem ordinary_product (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta (L m) s = (riemannZeta s * (central h).Lfun s) *
      (standardModel h J).Lfun s ^ 2 := by
  change _ = (riemannZeta s * (Partner.quadratic h).Lfun s) * (Geom.Packet.plane h J).Lfun s ^ 2
  rw [(Partner.quadratic_values h).1,(Geom.Packet.plane_values h J).1]
  exact (splitting_zeta h).ordinary s hs

theorem completed_product (s : ℂ) (hs : 1 < s.re) :
    dedekindScale (L m) s * dedekindZeta (L m) s =
      (completedRiemannZeta s * (central h).completed s) * (standardModel h J).completed s ^ 2 := by
  change _ = (completedRiemannZeta s * (Partner.quadratic h).completed s) *
    (Geom.Packet.plane h J).completed s ^ 2
  rw [(Partner.quadratic_values h).2,(Geom.Packet.plane_values h J).2]
  exact ((splitting_zeta h).completed s hs).symm

theorem product_germs {Z Λ : ℂ → ℂ} (hz : Meromorphic Z) (hl : Meromorphic Λ)
    (hZ : ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta (L m) s)
    (hΛ : ∀ s : ℂ, 1 < s.re → Λ s = dedekindScale (L m) s * Z s) (s : ℂ) :
    Z =ᶠ[𝓝[≠] s] ((unit m).Lfun * (central h).Lfun) * (standardModel h J).Lfun ^ 2 ∧
    Λ =ᶠ[𝓝[≠] s] ((unit m).completed * (central h).completed) * (standardModel h J).completed ^ 2 := by
  obtain ⟨ho,hc⟩ := splitting_germs h hz hl hZ hΛ s
  have ha : (unit m).Lfun = normal riemannZeta := (Geom.Packet.trivial_values (m := m)).1
  have hb : (unit m).completed = normal completedRiemannZeta :=
    (Geom.Packet.trivial_values (m := m)).2
  have ht : (central h).Lfun = signL m := (Partner.quadratic_values h).1
  have hu : (central h).completed = signCompleted m := (Partner.quadratic_values h).2
  have hv : (standardModel h J).Lfun = ordinary m (disc m) (level m) := (Geom.Packet.plane_values h J).1
  have hw : (standardModel h J).completed = complete m (disc m) (level m) := (Geom.Packet.plane_values h J).2
  rw [ha,hb,ht,hu,hv,hw]
  constructor
  · apply ho.trans
    filter_upwards [normal_germ zeta_meromorphic s] with z hne
    simp only [Pi.mul_apply,hne]
  · apply hc.trans
    filter_upwards [normal_germ completed_zeta_meromorphic s] with z hne
    simp only [Pi.mul_apply,hne]

end
end Level23.Artin.CubicFamily.Split
