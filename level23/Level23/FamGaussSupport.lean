module
public import Level23.FamPoissonResidue
public import Level23.FamLocalGauss
public import Level23.FamBinary

/-!
The symplectic Gram matrix J has square −N. A character sum can be
nonzero only on J ℤ². Translation by a lattice point completes the
square there. No diagonalization or invertibility of 2 modulo c is used.
-/
@[expose] public section
open Level23.FamPoisson
open scoped Classical
namespace Level23.Artin.CubicFamily.Form
noncomputable section

def J {R : ℝ} (f : Form R) (p : ℤ × ℤ) : ℤ × ℤ :=
  (-(f.B*p.1+2*f.C*p.2),2*f.A*p.1+f.B*p.2)

variable {N : ℕ} (f : Form (N : ℝ))

theorem det_level : 4*f.A*f.C-f.B^2 = (N : ℤ) := by
  exact_mod_cast f.level

theorem square_J (p : ℤ × ℤ) :
    f.J (f.J p) = (-(N:ℤ)*p.1,-(N:ℤ)*p.2) := by
  rw [← f.det_level]
  ext <;> simp only [J] <;> ring

theorem J_inj (hn : 0 < N) : Function.Injective f.J := by
  intro p q e
  have he := congrArg f.J e
  rw [square_J,square_J,Prod.mk.injEq] at he
  have h : -(N:ℤ) ≠ 0 := by omega
  exact Prod.ext (mul_left_cancel₀ h he.1) (mul_left_cancel₀ h he.2)

theorem value_J (p : ℤ × ℤ) :
    f.value (f.J p) = (N:ℤ) * f.value p := by
  rw [← f.det_level]
  simp only [value,J]
  ring

variable (a : ℤ) (c : ℕ) [NeZero c]

private theorem translate (s t : ZMod c) (q : ℤ × ℤ) :
    gauss f.A f.B f.C a c q =
      ∑ x : ZMod c, ∑ y : ZMod c, ZMod.stdAddChar ((a:ZMod c) *
        ((f.A:ZMod c)*(x+s)^2+(f.B:ZMod c)*(x+s)*(y+t)+(f.C:ZMod c)*(y+t)^2)+(x+s)*(q.2:ZMod c)-(y+t)*(q.1:ZMod c)) := by
  unfold gauss
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (Equiv.addRight t)]
  rfl

private theorem fixed_phase (q : ℤ × ℤ) (s t : ZMod c)
    (h : ∀ x y : ZMod c,
      ((f.A:ZMod c)*(x+s)^2+(f.B:ZMod c)*(x+s)*(y+t)+(f.C:ZMod c)*(y+t)^2) =
      ((f.A:ZMod c)*x^2+(f.B:ZMod c)*x*y+(f.C:ZMod c)*y^2))
    (hne : gauss f.A f.B f.C a c q ≠ 0) : s*(q.2:ZMod c)-t*(q.1:ZMod c) = (0 : ZMod c) := by
  have he : gauss f.A f.B f.C a c q =
      ZMod.stdAddChar (s*(q.2:ZMod c)-t*(q.1:ZMod c)) * gauss f.A f.B f.C a c q := by
    conv => lhs; rw [f.translate a c s t q]
    unfold gauss
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h x y,← AddChar.map_add_eq_mul]
    congr 1
    ring
  exact ZMod.injective_stdAddChar (by rw [AddChar.map_zero_eq_one]; exact mul_right_cancel₀ hne (he.symm.trans (one_mul _).symm))

private theorem divide (_hn : 0 < N) (k : ℕ) (hk : c = N*k)
    (z : ℤ) (hz : (k : ZMod c)*z = 0) : (N:ℤ) ∣ z := by
  have hd : (c:ℤ) ∣ (k:ℤ)*z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hz)
  have hc := NeZero.ne c
  have hkn : k ≠ 0 := by rintro rfl; simp [hk] at hc
  rw [hk,Nat.cast_mul,mul_comm (N:ℤ)] at hd
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hkn : (k:ℤ) ≠ 0)).mp hd

theorem in_range (hn : 0 < N) (hc : N ∣ c) (q : ℤ × ℤ)
    (hne : gauss f.A f.B f.C a c q ≠ 0) : q ∈ Set.range f.J := by
  obtain ⟨k,hk⟩ := hc
  have h0 : (k:ZMod c) * (4*f.A*f.C-(f.B:ZMod c)^2) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod c) f.det_level
    push_cast at this
    rw [this,← Nat.cast_mul,mul_comm,← hk,ZMod.natCast_self]
  have h1 := f.fixed_phase a c q (-2*(k:ZMod c)*f.C) (k*f.B) (by
    intro x y
    linear_combination ((k:ZMod c)*f.C - x) * h0) hne
  have h2 := f.fixed_phase a c q (k*f.B) (-2*(k:ZMod c)*f.A) (by
    intro x y
    linear_combination ((k:ZMod c)*f.A - y) * h0) hne
  obtain ⟨u,hu⟩ := divide c hn k hk (f.J q).1 (by
    simp only [J]; push_cast; linear_combination h1)
  obtain ⟨v,hv⟩ := divide c hn k hk (f.J q).2 (by
    simp only [J]; push_cast; linear_combination h2)
  refine ⟨(-u,-v), f.J_inj hn ?_⟩
  rw [square_J]
  exact Prod.ext (by simp [hu]) (by simp [hv])

theorem square_phase (d : ℤ) (had : (a : ZMod c) * d = 1) (p : ℤ × ℤ) :
    gauss f.A f.B f.C a c (f.J p) = gaussBinary f.A f.B f.C a c *
      ZMod.stdAddChar ((-d : ZMod c) * ((f.A:ZMod c)*(p.1:ZMod c)^2+(f.B:ZMod c)*(p.1:ZMod c)*(p.2:ZMod c)+(f.C:ZMod c)*(p.2:ZMod c)^2)) := by
  rw [f.translate a c (-(d:ZMod c)*(p.1:ZMod c)) (-(d:ZMod c)*(p.2:ZMod c)) (f.J p),gaussBinary,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [J]
  push_cast
  linear_combination ((d:ZMod c)*((f.A:ZMod c)*(p.1:ZMod c)^2+(f.B:ZMod c)*(p.1:ZMod c)*(p.2:ZMod c)+(f.C:ZMod c)*(p.2:ZMod c)^2)
    - x*(2*(f.A:ZMod c)*(p.1:ZMod c)+(f.B:ZMod c)*(p.2:ZMod c)) - y*((f.B:ZMod c)*(p.1:ZMod c)+2*(f.C:ZMod c)*(p.2:ZMod c))) * had

end
end Level23.Artin.CubicFamily.Form
