module
public import Level23.ArtinInduced
public import Level23.CubicIndUnramified

/-!
# The two inducing characters of the quadratic subgroup at level 23

Both orientations of the order-three character lead to the same Artin
representation. The reflection exchanges the two basis vectors.
-/
@[expose] public section
open NumberField Representation Level23.Monomial
namespace Level23.Artin.CubicInduction
noncomputable section

theorem reflection_inverts (h : H) :
    h.val * t = t * (h.val * h.val) := by
  rcases three _ h.property with hh|hh|hh
  · rw [hh]; simp
  · rw [hh, ← conjugate_a, ← mul_assoc, ← mul_assoc, t_sq, one_mul]
  · rw [hh]
    apply perm_bij.1
    simp only [map_mul, perm_a, perm_t]
    decide +kernel

theorem hv_opposite (h : H) :
    rho h.val (rho t v) = (chi ^ 2) h • rho t v := by
  rw [← Module.End.mul_apply, ← map_mul, reflection_inverts, map_mul, Module.End.mul_apply]
  change rho t (rho (h*h).val v) = _
  rw [hv, map_mul, map_smul, MonoidHom.pow_apply, sq]

def oppositeBasis := b.reindex (Equiv.swap 0 1)

theorem oppositeBasis_apply (i : Fin 2) : oppositeBasis i = rho (r i) (rho t v) := by
  rw [oppositeBasis, Module.Basis.reindex_apply, hb, ← Module.End.mul_apply, ← map_mul]
  fin_cases i <;> simp [r, t_sq]

def finiteInducedOpposite : (ind H.subtype (line (chi ^ 2))).Equiv rho :=
  orbitEquiv (chi ^ 2) rho (rho t v) hv_opposite r (fun g => (hr g).exists)
    oppositeBasis oppositeBasis_apply

def absoluteInducedOpposite : (ind Habs.subtype (line (chiAbs ^ 2))).Equiv absoluteRho :=
  orbitEquiv (chiAbs ^ 2) absoluteRho (rho t v) (fun h => hv_opposite (restriction.subgroupComap H h))
    rAbs (fun g => (hrAbs g).exists) oppositeBasis (fun i => by
      rw [oppositeBasis_apply]
      change _ = rho (restriction (rAbs i)) _
      rw [restriction_rAbs])

def inducingEquiv :
    (ind H.subtype (line chi)).Equiv (ind H.subtype (line (chi ^ 2))) :=
  finiteInduced.trans finiteInducedOpposite.symm

def absoluteInducingEquiv :
    (ind Habs.subtype (line chiAbs)).Equiv (ind Habs.subtype (line (chiAbs ^ 2))) :=
  absoluteInduced.trans absoluteInducedOpposite.symm

theorem chi_or_square {u : ℂ} (hu : u ^ 3 = 1) (hne : u ≠ 1) :
    u = z ∨ u = z ^ 2 := by
  have hc : u^2 + u + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hu
  have hd : (u-z) * (u-z^2) = 0 := by
    linear_combination hc - u * z_quad + z_primitive.pow_eq_one
  exact or_iff_not_imp_left.mpr fun h => sub_eq_zero.mp
    ((mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr h))

theorem chi_classify (χ : H →* ℂ) (hne : χ ≠ 1) : χ = chi ∨ χ = chi ^ 2 := by
  let A : H := ⟨a,a_mem⟩
  have he (ξ : H →* ℂ) (ha : χ A = ξ A) : χ = ξ := by
    apply MonoidHom.ext
    intro h
    rcases three h.val h.property with hh|hh|hh
    · rw [show h = 1 from Subtype.ext hh, map_one, map_one]
    · rw [show h = A from Subtype.ext hh, ha]
    · rw [show h = A*A from Subtype.ext hh, map_mul, map_mul, ha]
  have hc : (χ A)^3 = 1 := by rw [← map_pow, show A ^ 3 = 1 from Subtype.ext a_cubed, map_one]
  have hn : χ A ≠ 1 := fun h => hne (he 1 h)
  rcases chi_or_square hc hn with h|h
  · exact .inl (he chi (h.trans chi_a.symm))
  · exact .inr (he (chi ^ 2) (by rw [h, MonoidHom.pow_apply, show chi A = z from chi_a]))

theorem any_nontrivial_induces (χ : H →* ℂ) (hne : χ ≠ 1) :
    Nonempty ((ind H.subtype (line χ)).Equiv rho) := by
  rcases chi_classify χ hne with rfl|rfl
  · exact ⟨finiteInduced⟩
  · exact ⟨finiteInducedOpposite⟩

theorem any_nontrivial_induces_absolute (χ : H →* ℂ) (hne : χ ≠ 1) :
    Nonempty ((ind Habs.subtype (line (χ.comp (restriction.subgroupComap H)))).Equiv
      absoluteRho) := by
  rcases chi_classify χ hne with rfl|rfl
  · exact ⟨absoluteInduced⟩
  · exact ⟨absoluteInducedOpposite⟩


end
end Level23.Artin.CubicInduction
