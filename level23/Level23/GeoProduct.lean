module
public import Level23.GeoPacket
public import Level23.GeoZetaFinish

/-! The Dedekind zeta function of the cubic field from its integral ideals
and from the two automorphic constituents, including factors at bad primes. -/
@[expose] public section
open NumberField NumberField.Units Complex Filter Topology Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section
open Geom Reciprocity Adelic.Uniform
variable {m : Parameter} (h : System m) (J : Inducing h.datum)

theorem product_finite (p : Nat.Primes) :
    (fieldFactors m).poly p =
      (Packet.trivial (m := m)).factors.poly p * (Packet.plane h J).factors.poly p := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  rw [Packet.trivial_factors,line_poly,Packet.factors,← h.artin_factors J]
  simp only [fieldFactors,galoisFactors]
  rw [cubic_ideal_factor m p.val,
    determinant_eq m p (determinant_spec m p).choose_spec]
  rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X]

theorem product_infinite (s : ℂ) :
    dedekindScale (F m) s =
      (Packet.trivial (m := m)).factors.scale s * (Packet.plane h J).factors.scale s := by
  rw [← scale_eq_dedekind,Packet.trivial_factors,line_scale,Packet.factors,h.inducing_factors J]
  simp only [fieldScale,heckeFactors]
  ring

theorem product_germs {Z Λ : ℂ → ℂ} (hz : Meromorphic Z) (hl : Meromorphic Λ)
    (hZ : ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta (F m) s)
    (hΛ : ∀ s : ℂ, 1 < s.re → Λ s = dedekindScale (F m) s * Z s) (s : ℂ) :
    Z =ᶠ[𝓝[≠] s] (Packet.trivial (m := m)).Lfun * (Packet.plane h J).Lfun ∧
    Λ =ᶠ[𝓝[≠] s] (Packet.trivial (m := m)).completed * (Packet.plane h J).completed := by
  obtain ⟨ho,hc⟩ := h.cubicZeta.factorization_germs hz hl hZ hΛ s
  rw [Packet.trivial_values.1,Packet.trivial_values.2,
    (Packet.plane_values h J).1,(Packet.plane_values h J).2]
  constructor
  · apply ho.trans
    filter_upwards [normal_germ zeta_meromorphic s] with z hne
    rw [Pi.mul_apply,Pi.mul_apply,hne]
  · apply hc.trans
    filter_upwards [normal_germ completed_zeta_meromorphic s] with z hne
    rw [Pi.mul_apply,Pi.mul_apply,hne]

structure DedekindProduct : Prop where
  zeta : CubicZeta m
  finite : ∀ p : Nat.Primes, (fieldFactors m).poly p =
    (Packet.trivial (m := m)).factors.poly p * (Packet.plane h J).factors.poly p
  infinity : ∀ s, dedekindScale (F m) s =
    (Packet.trivial (m := m)).factors.scale s * (Packet.plane h J).factors.scale s
  ordinary : ∀ s : ℂ, 1 < s.re →
    dedekindZeta (F m) s = riemannZeta s * (Packet.plane h J).Lfun s
  completed : ∀ s : ℂ, 1 < s.re →
    dedekindScale (F m) s * dedekindZeta (F m) s =
      completedRiemannZeta s * (Packet.plane h J).completed s
  meromorphic : ∀ {Z Λ : ℂ → ℂ}, Meromorphic Z → Meromorphic Λ →
    (∀ s : ℂ, 1 < s.re → Z s = dedekindZeta (F m) s) →
    (∀ s : ℂ, 1 < s.re → Λ s = dedekindScale (F m) s * Z s) → ∀ s : ℂ,
    Z =ᶠ[𝓝[≠] s] (Packet.trivial (m := m)).Lfun * (Packet.plane h J).Lfun ∧
    Λ =ᶠ[𝓝[≠] s] (Packet.trivial (m := m)).completed * (Packet.plane h J).completed
  class_number : (Packet.plane h J).Lfun 1 =
    ((2 * Real.pi * regulator (F m) * classNumber (F m) / Real.sqrt (level m) : ℝ) : ℂ)
  positive : 0 < ((Packet.plane h J).Lfun 1).re

theorem System.dedekind_product : DedekindProduct h J := by
  refine ⟨h.cubicZeta,product_finite h J,product_infinite h J,?_,?_,
    product_germs h J,?_,?_⟩
  · rw [(Packet.plane_values h J).1]
    exact h.cubicZeta.factorization
  · rw [(Packet.plane_values h J).2]
    exact fun _ hs => (h.cubicZeta.completed_ideals hs).symm
  · rw [(Packet.plane_values h J).1]
    exact h.cubicZeta.class_number_formula
  · rw [(Packet.plane_values h J).1]
    exact h.cubicZeta.positive

end
end Level23.Artin.CubicFamily
