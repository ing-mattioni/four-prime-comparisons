module
public import Level23.DescentScalar
public import Level23.MotivePermutation

/-!
Scalar descent on degree-zero permutation spaces for finite G-sets.
The acting group may be infinite. We average a linear projection over the
finite image, then descend the resulting projector up to conjugacy.
-/
@[expose] public section
open Level23.ArtinMotive
namespace Level23.LineB.Descent
noncomputable section

variable {Γ X K : Type*} [Group Γ] [Fintype X] [DecidableEq X] [Field K]
  {σ : Γ →* Equiv.Perm X}

omit [DecidableEq X] in
theorem finite_image_splitting [CharZero K] (W : Subrepresentation (hZero K σ)) :
    ∃ T : Module.End K (X → K), IsIdempotentElem T ∧
      LinearMap.range T = W.toSubmodule ∧ ∀ g, Commute T (hZero K σ g) := by
  classical
  let G := σ.range
  let _ : Fintype G := Fintype.ofFinite G
  let ρ := hZero K σ.range.subtype
  have act (g : Γ) : ρ (σ.rangeRestrict g) = hZero K σ g := by
    ext x y
    simp [ρ,hZero_apply]
  have hw (s : G) {x : X → K} (hx : x ∈ W.toSubmodule) : ρ s x ∈ W.toSubmodule := by
    obtain ⟨g,rfl⟩ := σ.rangeRestrict_surjective s
    rw [act]
    exact W.apply_mem_toSubmodule g hx
  obtain ⟨V,hV⟩ := W.toSubmodule.exists_isCompl
  let P := W.toSubmodule.projection V hV
  let A (s : G) := ρ s * P * ρ s⁻¹
  let T := (Fintype.card G : K)⁻¹ • ∑ s : G, A s
  have mem (x : X → K) : T x ∈ W.toSubmodule := by
    simp only [T, LinearMap.smul_apply,LinearMap.sum_apply]
    apply W.toSubmodule.smul_mem
    exact W.toSubmodule.sum_mem fun s _ => hw s (Submodule.projection_apply_mem hV _)
  have fix {x : X → K} (hx : x ∈ W.toSubmodule) : T x = x := by
    have h (s : G) : A s x = x := by
      change ρ s (W.toSubmodule.projection V hV (ρ s⁻¹ x)) = x
      rw [Submodule.projection_apply_of_mem_left hV (hw s⁻¹ hx)]
      change (ρ s * ρ s⁻¹) x = x
      rw [← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
    have hn : (Fintype.card G : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [T, LinearMap.smul_apply,LinearMap.sum_apply,h,Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ hn]
  refine ⟨T,LinearMap.ext (fun x => fix (mem x)),?_,?_⟩
  · exact le_antisymm (by rintro _ ⟨x,rfl⟩; exact mem x)
      (fun x hx => ⟨x,fix hx⟩)
  · intro g
    rw [← act]
    let t := σ.rangeRestrict g
    have ht : (∑ s : G, A s) * ρ t = ρ t * ∑ s : G, A s := by
      rw [Finset.sum_mul,Finset.mul_sum,
        ← Equiv.sum_comp (Equiv.mulLeft t) (fun s : G => A s * ρ t)]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [A,mul_assoc,← map_mul]
      rw [map_mul,mul_assoc]
    change T * ρ t = ρ t * T
    dsimp only [T]
    rw [smul_mul_assoc,mul_smul_comm,ht]

theorem perm_matrix_extend (k : Type*) [Field k] [Algebra k K] (g : Γ) :
    (algebraMap k K).mapMatrix (LinearMap.toMatrix' (hZero k σ g)) =
      LinearMap.toMatrix' (hZero K σ g) := by
  ext i j
  change algebraMap k K (LinearMap.toMatrix' (hZero k σ g) i j) = _
  simp [LinearMap.toMatrix'_apply,hZero_apply,Pi.single_apply]

theorem finite_set_descent (k : Type*) [Field k] [IsAlgClosed k] [Algebra k K] [CharZero K]
    (W : Subrepresentation (hZero K σ)) :
    ∃ (p : Matrix X X K) (q : Matrix X X k) (u : Matrix X X K),
      IsIdempotentElem p ∧ LinearMap.range (Matrix.toLin' p) = W.toSubmodule ∧
      (∀ g, Commute p (LinearMap.toMatrix' (hZero K σ g))) ∧
      IsIdempotentElem q ∧ (∀ g, Commute q (LinearMap.toMatrix' (hZero k σ g))) ∧
      IsUnit u ∧ (∀ g, Commute u (LinearMap.toMatrix' (hZero K σ g))) ∧
      u * p = (algebraMap k K).mapMatrix q * u := by
  obtain ⟨T,ht,hr,hc⟩ := finite_image_splitting W
  let p := LinearMap.toMatrix' T
  have hp : IsIdempotentElem p := by
    change LinearMap.toMatrix' T * LinearMap.toMatrix' T = _
    rw [← LinearMap.toMatrix'_mul,ht.eq]
  have he (g : Γ) : Commute p (LinearMap.toMatrix' (hZero K σ g)) := by
    change LinearMap.toMatrix' T * _ = _ * LinearMap.toMatrix' T
    rw [← LinearMap.toMatrix'_mul,← LinearMap.toMatrix'_mul,(hc g).eq]
  obtain ⟨q,u,hq,heq,hu,heu,hv⟩ := projector_over_base
    (fun g => LinearMap.toMatrix' (hZero k σ g)) p hp (fun g => by
      rw [perm_matrix_extend]; exact he g)
  refine ⟨p,q,u,hp,?_,he,hq,heq,hu,?_,hv⟩
  · simpa only [p,Matrix.toLin'_toMatrix'] using hr
  · intro g
    rw [← perm_matrix_extend k]
    exact heu g

end
end Level23.LineB.Descent
