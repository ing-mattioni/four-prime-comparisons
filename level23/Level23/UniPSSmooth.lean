module
public import Level23.UniPSAction

/-! Generation of all smooth vectors, algebraic irreducibility, admissibility and totality. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Metric
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Principal (Mat diag_ne tri_mul tri_inv tri_diag evalChar evalChar_mul evalChar_coe
  avgK avg_conj avg_add avg_smul avg_pos avg_nonneg avg_invariant integral_cell up down big_chart
  ball_cyclic finite_cells)

local instance factUniPSSmooth (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place} [Spec v]

namespace Param
variable (P : Param v)

theorem gap : P.factor (down v) - P.factor (up v) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have h := P.factor_sq (b := down v) (by simp [down,scale])
  rw [he,P.factor_sq (b := up v) (by simp [up,scale])] at h
  simp only [down,up,scale,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Units.val_one,norm_one,Complex.ofReal_one,div_one] at h
  have hp : ‖(uniformizer v).val‖ < 1 := Padic.norm_p_lt_one
  have hp' := norm_pos_iff.mpr (uniformizer v).ne_zero
  have hh : ‖(uniformizer v).val‖ = 1 / ‖(uniformizer v).val‖ := by exact_mod_cast h
  exact (not_lt.mpr hp.le) (hh.symm ▸ (one_lt_div hp').mpr hp)

theorem std_large (g : Mat v) (h : ‖g 1 1‖ ≤ ‖g 1 0‖) :
    P.standard (g * down v) = P.factor (up v) * P.standard g := by
  obtain ⟨b,t,hb,ht,rfl⟩ := big_chart g h
  have he : upper t * down v = down v * upper (t * (uniformizer v).val) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper,down,scale,Matrix.mul_apply,Fin.sum_univ_two]
  have hm : ‖t * (uniformizer v).val‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) Padic.norm_p_lt_one.le).trans ht
  rw [mul_assoc,he,← mul_assoc,P.standard_right _ _ (upper_levelP _ hm),
    P.standard_right _ _ (upper_levelP _ ht),mul_assoc,down,weylP_scale,
    P.standard_left b hb,P.standard_left b hb,
    P.standard_left _ (by simp [scale]),up,mul_left_comm]

theorem std_small (x : localRing v) (hx : ‖x‖ < 1) : P.standard (lower x) = 1 := by
  simpa only [one_mul,P.standard_one] using P.standard_right 1 _ (lower_levelP x hx)

theorem std_down (hv : ¬bad v) (x : localRing v) (hx : ‖x‖ < 1) :
    P.standard (lower x * down v) = P.factor (down v) := by
  have ht : ‖x / (uniformizer v).val‖ ≤ 1 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (uniformizer v).ne_zero),one_mul,
      uniformizer_val,Padic.norm_p]
    simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).mp (by simpa using hx)
  have he : lower x * down v = down v * lower (x / (uniformizer v).val) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [down,lower,scale,Matrix.mul_apply,Fin.sum_univ_two,
      mul_div_cancel₀ _ (uniformizer v).ne_zero]
  rw [he,P.standard_cell (by simp [down,scale]) ((levelP_away hv _).mpr (by
    rw [norm_div] at ht
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [lower,ht]))]

theorem standard_generates (W : Submodule ℂ (Mat v → ℂ)) (hw : W ≤ P.smooth)
    (hs : ∀ f ∈ W, ∀ h : Mat v, (fun g => f (g*h)) ∈ W) (hu : P.standard ∈ W) :
    W = P.smooth := by
  have he : ∃ u ∈ W, (∀ x : localRing v, u (lower x) = if ‖x‖ < 1 then 1 else 0) ∧
      u (weylP v) = 0 := by
    by_cases hv : bad v
    · refine ⟨_,hu,?_,P.standard_weyl hv⟩
      intro x
      split
      · exact P.std_small _ ‹_›
      rename_i hx
      obtain ⟨b,k,hb,hk,he⟩ := upper_cell (lower x) (by simpa [lower] using le_of_not_gt hx)
      rw [he,P.standard_right _ _ hk,P.standard_left _ hb,P.standard_weyl hv,mul_zero]
    refine ⟨_,W.smul_mem (P.factor (down v) - P.factor (up v))⁻¹
      (W.sub_mem (hs _ hu (down v)) (W.smul_mem (P.factor (up v)) hu)),?_,?_⟩
    · intro x
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      split
      · rename_i hx
        rw [P.std_down hv x hx,P.std_small x hx,mul_one,inv_mul_cancel₀ P.gap]
      rename_i hx
      rw [P.std_large (lower x) (by simpa [lower] using le_of_not_gt hx),sub_self,mul_zero]
    · simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      rw [P.std_large (weylP v) (by simp [weylP]),sub_self,mul_zero]
  obtain ⟨u,hU,h0,hinf⟩ := he
  refine le_antisymm hw ?_
  intro f hf
  exact ball_cyclic v P.factor P.factor_ne W hs (fun _ h => (hw h).2)
    u hU h0 hinf f hf.1 hf.2

theorem standard_cyclic :
    Submodule.span ℂ (Set.range fun h : Mat v => fun g => P.standard (g*h)) = P.smooth := by
  let W := Submodule.span ℂ (Set.range fun h : Mat v => fun g => P.standard (g*h))
  apply P.standard_generates W
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact P.smooth_trans P.standard_mem g
  · intro f hf g
    unfold W at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h,rfl⟩ := hx
      exact Submodule.subset_span ⟨g*h,by funext y; simp [mul_assoc]⟩
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact W.add_mem hx hy
    | smul a x _ hx => exact W.smul_mem a hx
  · exact Submodule.subset_span ⟨1,by funext g; simp⟩

def invariants (U : Subgroup (Mat v)) : Submodule ℂ P.smooth where
  carrier := {f | ∀ g u, u ∈ U → f.val (g*u) = f.val g}
  add_mem' := by
    intro f h hf hh g k hk
    exact congrArg₂ (· + ·) (hf g k hk) (hh g k hk)
  zero_mem' := by intro g k _; rfl
  smul_mem' := by
    intro c f hf g k hk
    exact congrArg (c * ·) (hf g k hk)

theorem admissible (U : Subgroup (Mat v)) (h : IsOpen (U : Set (Mat v))) :
    FiniteDimensional ℂ (P.invariants U) := by
  obtain ⟨s,hs⟩ := finite_cells U h
  let T : P.invariants U →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun f x => f.val.val x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine FiniteDimensional.of_injective (V₂ := ↥s → ℂ) T ?_
  intro f g he
  apply Subtype.ext
  apply Subtype.ext
  funext y
  obtain ⟨b,x,k,hb,hk,rfl⟩ := hs y
  have hc : f.val.val x.val = g.val.val x.val := congrFun he x
  rw [f.val.property.2 b hb,g.val.property.2 b hb,f.property _ k hk,g.property _ k hk,hc]

private def smoothOpen : Submodule ℂ (Mat v → ℂ) where
  carrier := {f | ∃ U : Subgroup (Mat v), IsOpen (U : Set (Mat v)) ∧
    ∀ g u, u ∈ U → f (g*u) = f g}
  add_mem' := by
    rintro f h ⟨U,hU,hf⟩ ⟨V,hV,hh⟩
    exact ⟨U ⊓ V,hU.inter hV,fun g k hk => congrArg₂ (· + ·)
      (hf g k hk.1) (hh g k hk.2)⟩
  zero_mem' := ⟨⊤,isOpen_univ,fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨U,hU,hf⟩
    exact ⟨U,hU,fun g k hk => congrArg (c * ·) (hf g k hk)⟩

theorem smooth_open (f : P.smooth) :
    ∃ U : Subgroup (Mat v), IsOpen (U : Set (Mat v)) ∧ f ∈ P.invariants U := by
  have h : P.smooth ≤ smoothOpen (v := v) := by
    rw [← P.standard_cyclic]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    let U := (levelP v).comap (MulAut.conj a⁻¹).toMonoidHom
    have ho : IsOpen (U : Set (Mat v)) := by
      change IsOpen ((fun x => a⁻¹ * x * a⁻¹⁻¹) ⁻¹' (levelP v : Set (Mat v)))
      exact (levelP_open v).preimage ((continuous_const.mul continuous_id).mul continuous_const)
    refine ⟨U,ho,?_⟩
    intro g x hx
    have he := P.standard_right (g*a) _ (show a⁻¹ * x * a⁻¹⁻¹ ∈ levelP v from hx)
    rwa [inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel_right] at he
  exact h f.property

theorem translate_lc (f : P.smooth) :
    IsLocallyConstant (fun x : Mat v => P.translate x f) := by
  obtain ⟨U,hU,hf⟩ := P.smooth_open f
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hc : Continuous (fun y : Mat v => x⁻¹ * y) :=
    continuous_const.mul continuous_id
  have h : Tendsto (fun y : Mat v => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    simpa using hc.tendsto x
  filter_upwards [h.eventually (hU.mem_nhds U.one_mem)] with y hy
  have he : P.translate (x⁻¹ * y) f = f := Subtype.ext (funext fun g => hf g _ hy)
  change P.translate y f = P.translate x f
  exact (by rw [← P.translate_mul,mul_inv_cancel_left] : P.translate x
    (P.translate (x⁻¹ * y) f) = P.translate y f).symm.trans (congrArg (P.translate x) he)

theorem orbit_sum (U : Subgroup (Mat v)) (hc : IsCompact (U : Set (Mat v))) (f : P.smooth) :
    ∃ s : Finset P.smooth, s.Nonempty ∧ (∀ t ∈ s, ∃ k ∈ U, P.translate k f = t) ∧
      (∑ t ∈ s, t) ∈ P.invariants U := by
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hc
  have hf : (Set.range fun k : U => P.translate k.val f).Finite :=
    ((P.translate_lc f).comp_continuous continuous_subtype_val).range_finite
  let s := hf.toFinset
  have hs (x : P.smooth) : x ∈ s ↔ ∃ k : U, P.translate k.val f = x := hf.mem_toFinset
  have hm (x : P.smooth) (hx : x ∈ s) (k : Mat v) (hk : k ∈ U) :
      P.translate k x ∈ s := by
    obtain ⟨l,rfl⟩ := (hs x).mp hx
    exact (hs _).mpr ⟨⟨k*l.val,U.mul_mem hk l.property⟩,P.translate_mul k _ _⟩
  refine ⟨s,⟨_,(hs _).mpr ⟨1,rfl⟩⟩,?_,?_⟩
  · intro x hx
    obtain ⟨k,rfl⟩ := (hs x).mp hx
    exact ⟨_,k.property,rfl⟩
  intro g k hk
  suffices he : P.translate k (∑ t ∈ s, t) = ∑ t ∈ s, t from
    congrArg (fun h : P.smooth => h.val g) he
  rw [map_sum]
  refine Finset.sum_bij' (fun x _ => P.translate k x) (fun x _ => P.translate k⁻¹ x)
    (fun x hx => hm _ hx _ hk) (fun x hx => hm _ hx _ (U.inv_mem hk))
    (fun _ _ => ?_) (fun _ _ => ?_) (fun _ _ => rfl)
  · rw [← P.translate_mul,inv_mul_cancel,P.translate_one]
  · rw [← P.translate_mul,mul_inv_cancel,P.translate_one]

theorem seed_fixed (k : Mat v) (hk : k ∈ levelP v) : P.translate k P.seed = P.seed :=
  Subtype.ext (funext fun g => P.standard_right g k hk)

theorem seed_total (W : Submodule ℂ P.smooth) (hw : ∀ g, P.translate g P.seed ∈ W) :
    W = ⊤ := by
  have he : P.smooth ≤ W.map P.smooth.subtype := by
    apply le_trans P.standard_cyclic.ge
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact ⟨_,hw g,rfl⟩
  apply top_unique
  intro f _
  obtain ⟨g,hg,h⟩ := he f.property
  rwa [← show g = f from Subtype.ext h]

theorem seed_detects (f : P.smooth) (hf : f ≠ 0) :
    ∃ g, P.pair P.seed (P.translate g f) ≠ 0 := by
  by_contra! h
  let W : Submodule ℂ P.smooth :=
    { carrier := {t | P.pair t f = 0}
      zero_mem' := by simp [← P.inner_embed]
      add_mem' := fun {x y} hx hy => by
        change P.pair x f = 0 at hx
        change P.pair y f = 0 at hy
        exact (P.pair_add x y f).trans (by rw [hx,hy,zero_add])
      smul_mem' := fun c {x} hx => by
        change P.pair x f = 0 at hx
        exact (P.pair_smul x f c).trans (by rw [hx,mul_zero]) }
  have he : W = ⊤ := by
    apply P.seed_total
    intro g
    change P.pair (P.translate g P.seed) f = 0
    rw [← P.invariant _ _ g⁻¹,← P.translate_mul,inv_mul_cancel,P.translate_one,h]
  have hz : P.pair f f = 0 := (show f ∈ W by rw [he]; exact Submodule.mem_top)
  have hp := P.pair_pos f hf
  rw [hz] at hp
  exact lt_irrefl _ hp

theorem smooth_irreducible (W : Submodule ℂ P.smooth)
    (hw : ∀ g, ∀ f ∈ W, P.translate g f ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hn : W = ⊥
  · exact Or.inl hn
  right
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨g,hg⟩ := P.seed_detects f hf'
  obtain ⟨s,hs,hs',hsu⟩ := P.orbit_sum (levelP v) (levelP_compact v) (P.translate g f)
  let a := ∑ x ∈ s, x
  have ha : a ∈ W := by
    apply W.sum_mem
    intro t ht
    obtain ⟨k,_,rfl⟩ := hs' t ht
    exact hw k _ (hw g _ hf)
  have hp : P.pair P.seed a = s.card * P.pair P.seed (P.translate g f) := by
    calc
      _ = ∑ x ∈ s, P.pair P.seed x := by
        unfold a
        simp_rw [← P.inner_embed]
        rw [map_sum,inner_sum]
      _ = ∑ _x ∈ s, P.pair P.seed (P.translate g f) := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨k,hk,rfl⟩ := hs' x hx
        simpa only [P.seed_fixed _ hk] using P.invariant P.seed (P.translate g f) k
      _ = _ := by simp
  have he : a = a.val 1 • P.seed :=
    Subtype.ext (funext fun x => P.fixed_unique _ a.property hsu x)
  have hnz : a.val 1 ≠ 0 := by
    intro hz
    have ha0 : a = 0 := he.trans (by rw [hz,zero_smul])
    rw [ha0,← P.inner_embed,map_zero,inner_zero_right] at hp
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hs.card_pos.ne') hg) hp.symm
  have hseed : P.seed ∈ W := by
    have h := W.smul_mem (a.val 1)⁻¹ (show a.val 1 • P.seed ∈ W by rwa [← he])
    rw [smul_smul,inv_mul_cancel₀ hnz,one_smul] at h
    exact h
  exact P.seed_total W (fun k => hw k _ hseed)

def hilbertInvariants (K : Subgroup (Mat v)) : Submodule ℂ P.H where
  carrier := {x | ∀ k ∈ K, P.π k x = x}
  add_mem' := by
    intro x y hx hy k hk
    rw [map_add,hx k hk,hy k hk]
  zero_mem' := by intro k _; rw [map_zero]
  smul_mem' := by
    intro a x hx k hk
    rw [map_smul,hx k hk]

theorem embed_fixed (K : Subgroup (Mat v)) (f : P.smooth) :
    P.embed f ∈ P.hilbertInvariants K ↔ f ∈ P.invariants K := by
  constructor
  · intro h g k hk
    have he := h k hk
    rw [P.π_embed] at he
    exact congrFun (congrArg Subtype.val (P.injective he)) g
  intro h k hk
  rw [P.π_embed]
  exact congrArg P.embed (Subtype.ext (funext fun g => h g k hk))

theorem compact_fixed (K : Subgroup (Mat v)) (ho : IsOpen (K : Set (Mat v)))
    (hc : IsCompact (K : Set (Mat v))) (x : P.H) (hx : x ∈ P.hilbertInvariants K) :
    x ∈ (P.invariants K).map P.embed := by
  let _ := P.admissible K ho
  have hw := ((P.invariants K).map P.embed).closed_of_finiteDimensional
  apply hw.closure_eq.subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨f,rfl⟩,hf⟩ := Metric.mem_closure_iff.mp (P.dense x) ε hε
  obtain ⟨s,hs,hk,hm⟩ := P.orbit_sum K hc f
  have hball (t : P.smooth) (ht : t ∈ s) : P.embed t ∈ ball x ε := by
    obtain ⟨k,hk',rfl⟩ := hk t ht
    rw [mem_ball,dist_comm,← P.π_embed]
    calc
      dist x (P.π k (P.embed f)) = dist (P.π k x) (P.π k (P.embed f)) := by rw [hx k hk']
      _ = dist x (P.embed f) := (P.π k).isometry.dist_eq _ _
      _ < ε := hf
  let w : P.smooth → ℝ := fun _ => 1
  have hp : 0 < ∑ t ∈ s, w t := by simpa [w] using hs
  have hdist : s.centerMass w P.embed ∈ ball x ε :=
    (convex_ball x ε).centerMass_mem (fun _ _ => zero_le_one) hp hball
  refine ⟨s.centerMass w P.embed,?_,by rw [dist_comm]; exact hdist⟩
  change _ ∈ (P.invariants K).map P.embed
  rw [Finset.centerMass,← Complex.coe_smul]
  apply Submodule.smul_mem
  simp only [w,one_smul]
  exact ⟨_,hm,map_sum P.embed (fun t => t) s⟩

theorem hilbert_fixed (K : Subgroup (Mat v)) (ho : IsOpen (K : Set (Mat v))) :
    P.hilbertInvariants K = (P.invariants K).map P.embed := by
  apply le_antisymm
  · intro x hx
    let V := levelP v ⊓ K
    have hc : IsCompact (V : Set (Mat v)) :=
      (levelP_compact v).inter_right (K.isClosed_of_isOpen ho)
    have hV : x ∈ P.hilbertInvariants V := fun k hk => hx k hk.2
    obtain ⟨f,_,rfl⟩ := P.compact_fixed V ((levelP_open v).inter ho) hc x hV
    exact ⟨f,(P.embed_fixed K f).mp hx,rfl⟩
  rintro _ ⟨f,hf,rfl⟩
  exact (P.embed_fixed K f).mpr hf

theorem hilbert_admissible (K : Subgroup (Mat v)) (ho : IsOpen (K : Set (Mat v))) :
    FiniteDimensional ℂ (P.hilbertInvariants K) := by
  let _ := P.admissible K ho
  rw [P.hilbert_fixed K ho]
  infer_instance

theorem smooth_vectors (x : P.H) :
    (∃ K : Subgroup (Mat v), IsOpen (K : Set (Mat v)) ∧ ∀ k ∈ K, P.π k x = x) ↔
      x ∈ LinearMap.range P.embed := by
  constructor
  · rintro ⟨K,hK,hx⟩
    change x ∈ P.hilbertInvariants K at hx
    rw [P.hilbert_fixed K hK] at hx
    obtain ⟨f,_,rfl⟩ := hx
    exact ⟨f,rfl⟩
  rintro ⟨f,rfl⟩
  obtain ⟨K,hK,hf⟩ := P.smooth_open f
  exact ⟨K,hK,(P.embed_fixed K f).mpr hf⟩

theorem smooth_total (V : Submodule ℂ P.smooth) (hV : ∀ g, P.translate g P.seed ∈ V) :
    V = ⊤ := by
  have hs : P.smooth ≤ V.map P.smooth.subtype := by
    conv_lhs => rw [← P.standard_cyclic]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact ⟨_,hV g,rfl⟩
  apply top_unique
  intro f _
  obtain ⟨u,hu,he⟩ := hs f.property
  exact (show u = f from Subtype.ext he) ▸ hu

theorem total (W : Submodule ℂ P.H) (hc : IsClosed (W : Set P.H))
    (hw : ∀ g, P.π g P.unit ∈ W) : W = ⊤ := by
  have ht : W.comap P.embed = ⊤ := by
    apply P.smooth_total
    intro g
    have hh := W.smul_mem P.scalar⁻¹ (hw g)
    rw [P.act_unit,smul_smul,inv_mul_cancel₀ P.scalar_ne,one_smul] at hh
    exact hh
  apply top_unique
  intro x _
  refine P.dense.induction_on (p := fun y => y ∈ W) x hc ?_
  intro f
  change f ∈ W.comap P.embed
  rw [ht]
  exact Submodule.mem_top

abbrev smoothRep := Principal.normalizedInduction P.first P.second

theorem smoothRep_irreducible : P.smoothRep.IsIrreducible := by
  let _ : Nontrivial P.smooth :=
    ⟨P.seed,0,fun h => P.vector_ne ((congrArg P.embed h).trans (map_zero P.embed))⟩
  let _ : Nontrivial (Subrepresentation P.smoothRep) := by
    refine ⟨⊥,⊤,fun h => ?_⟩
    exact (bot_ne_top : (⊥ : Submodule ℂ P.smooth) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  have he := P.smooth_irreducible W.toSubmodule (fun g _ h => W.apply_mem_toSubmodule g h)
  exact Subrepresentation.toSubmodule_injective (he.resolve_left
    (fun h => hW (Subrepresentation.toSubmodule_injective h)))

theorem smooth_commutant (T : P.smooth →ₗ[ℂ] P.smooth)
    (ht : ∀ g f, T (P.translate g f) = P.translate g (T f)) :
    ∃ c : ℂ, ∀ f, T f = c • f := by
  let c := (T P.seed).val 1
  have hk (g k : Mat v) (hk : k ∈ levelP v) :
      (T P.seed).val (g*k) = (T P.seed).val g := by
    rw [← translate_apply,← ht,P.seed_fixed _ hk]
  have hs : T P.seed = c • P.seed :=
    Subtype.ext (funext fun x => P.fixed_unique _ (T P.seed).property hk x)
  let S := T - c • LinearMap.id
  have he : LinearMap.ker S = ⊤ := by
    apply P.seed_total
    intro g
    change T (P.translate g P.seed) - c • P.translate g P.seed = 0
    rw [ht,hs,map_smul,sub_self]
  refine ⟨c,fun f => sub_eq_zero.mp ?_⟩
  exact (show f ∈ LinearMap.ker S by rw [he]; exact Submodule.mem_top)

end Param
end
end Level23.Adelic.Uniform
