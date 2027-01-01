module
public import Level23.UniHecke
public import Level23.UniCellCoeff
public import Level23.UniPSSpherical
public import Level23.UniParameters
public import Level23.UniHilbSlot

/-! Mixed matrix coefficients. Both Hecke equations are essential because
two vectors with the same local type need not be equal. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform.Form
noncomputable section
variable {D : Datum} (B : Form D)

theorem mul_act (g h : G A) (x : B.H) : B.π (g*h) x = B.π g (B.π h x) := by
  rw [map_mul]; rfl

theorem inner_inverse (g : G A) (x y : B.H) :
    inner ℂ x (B.π g⁻¹ y) = inner ℂ (B.π g x) y := by
  rw [← (B.π g).inner_map_map x (B.π g⁻¹ y),← B.mul_act,mul_inv_cancel,map_one]
  rfl

variable (v : Place)
structure LocalLine (x : B.H) : Prop where
  fixed : ∀ k ∈ D.K v, B.π (embedP v k) x = x
  eigen : ∑ i : D.Indices v, B.π (embedP v (D.shift v i)) x = D.eigenvalue v • x

theorem local_vector : B.LocalLine v B.vector := ⟨B.fixedP v,B.hecke v⟩

theorem local_map {x : B.H} (hx : B.LocalLine v x)
    (T : B.H →ₗ[ℂ] B.H)
    (ht : ∀ k y, T (B.π (embedP v k) y) = B.π (embedP v k) (T y)) :
    B.LocalLine v (T x) := by
  constructor
  · intro k hk
    rw [← ht,hx.fixed k hk]
  · simp_rw [← ht,← map_sum,hx.eigen,map_smul]

theorem local_translate {x : B.H} (hx : B.LocalLine v x) (g : G A)
    (hg : ∀ s, Commute (embedP v s) g) : B.LocalLine v (B.π g x) := by
  apply B.local_map v hx (B.π g).toLinearEquiv.toLinearMap
  intro s y
  change B.π g (B.π (embedP v s) y) = B.π (embedP v s) (B.π g y)
  rw [← B.mul_act,← B.mul_act,(hg s).eq]

theorem local_smul {x : B.H} (hx : B.LocalLine v x) (c : ℂ) : B.LocalLine v (c • x) := by
  constructor
  · intro k hk
    rw [map_smul,hx.fixed k hk]
  · simp_rw [map_smul,← Finset.smul_sum,hx.eigen,smul_comm c]

theorem local_pure : B.LocalLine v B.pure := B.local_smul v (B.local_vector v) _

theorem local_sub {x y : B.H} (hx : B.LocalLine v x) (hy : B.LocalLine v y) :
    B.LocalLine v (x-y) := by
  constructor
  · intro k hk
    rw [map_sub,hx.fixed k hk,hy.fixed k hk]
  · simp_rw [map_sub,Finset.sum_sub_distrib,hx.eigen,hy.eigen,smul_sub]

theorem mixed {x y : B.H} (hx : B.LocalLine v x) (hy : B.LocalLine v y) :
    @SphericalData v (D.spec v) (fun g => inner ℂ x (B.π (embedP v g) y)) := by
  let _ := D.spec v
  constructor
  · intro g k hk
    rw [map_mul,B.mul_act,← (B.π (embedP v k)).inner_map_map x (B.π (embedP v g) y),
      hx.fixed k hk]
  · intro g k hk
    rw [map_mul,B.mul_act,hy.fixed k hk]
  · intro t g
    rw [map_mul,B.mul_act,B.centerP,inner_smul_right]
    rfl
  · intro g
    have H := hy.eigen
    change ∑ i : Ixp v, B.π (embedP v (primeShift v i)) y = D.eigenvalue v • y at H
    simp only [map_mul (embedP v),B.mul_act,← inner_sum,← map_sum,H,map_smul,inner_smul_right]
    rfl
  · intro g
    have H := hx.eigen
    change ∑ i : Ixp v, B.π (embedP v (primeShift v i)) x = D.eigenvalue v • x at H
    simp only [map_mul (embedP v),map_inv (embedP v),B.mul_act,B.inner_inverse,
      ← sum_inner,H,inner_smul_left]
    rfl

theorem mixed_scalar {x y : B.H} (hx : B.LocalLine v x) (hy : B.LocalLine v y)
    (g : G (localRing v)) :
    inner ℂ x (B.π (embedP v g) y) = inner ℂ x y * @Param.coeff v (D.spec v) (D.parameter v) g := by
  let _ := D.spec v
  have he := (B.mixed v hx hy).scalar (D.parameter v).spherical (D.parameter v).coeff_one g
  rw [map_one,map_one] at he
  exact he

end
end Level23.Adelic.Uniform.Form
