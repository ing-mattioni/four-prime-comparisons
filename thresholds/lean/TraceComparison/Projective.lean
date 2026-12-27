import Std

/-!
Finite projective counts for the mixed comparison. We generate the actions
on four letters from all four-tuples, compute the sign and the action on
the three pairings, then count by order on each possible projective fibre.
No analytic or Galois interpretation of these counts is needed here.
-/

namespace TraceComparison.Projective

/-- Images of the letters 0,1,2,3 in that order. -/
structure Row where
  a : Fin 4
  b : Fin 4
  c : Fin 4
  d : Fin 4
  deriving DecidableEq

def act (g : Row) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => g.a
  | 1 => g.b
  | 2 => g.c
  | _ => g.d

def one : Row := ⟨0, 1, 2, 3⟩

def comp (g h : Row) : Row :=
  ⟨act g h.a, act g h.b, act g h.c, act g h.d⟩

theorem act_comp (g h : Row) (i : Fin 4) :
    act (comp g h) i = act g (act h i) := by
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases4 with rfl | rfl | rfl | rfl <;> rfl

def distinct (g : Row) : Bool := decide [g.a, g.b, g.c, g.d].Nodup

def s4 : List Row :=
  let f := List.finRange 4
  (f.flatMap fun a => f.flatMap fun b => f.flatMap fun c =>
    f.map fun d => Row.mk a b c d).filter distinct

theorem mem_s4 (g : Row) : g ∈ s4 ↔ distinct g = true := by
  obtain ⟨a, b, c, d⟩ := g
  have mem (i : Fin 4) : i ∈ List.finRange 4 := by revert i; decide +kernel
  unfold s4
  rw [List.mem_filter]
  exact ⟨And.right, fun h => ⟨List.mem_flatMap.mpr ⟨a, mem a,
      List.mem_flatMap.mpr ⟨b, mem b,
      List.mem_flatMap.mpr ⟨c, mem c, List.mem_map.mpr ⟨d, mem d, rfl⟩⟩⟩⟩, h⟩⟩

theorem mem_s4_iff_injective (g : Row) :
    g ∈ s4 ↔ ∀ i j : Fin 4, act g i = act g j → i = j := by
  rw [mem_s4]
  obtain ⟨a, b, c, d⟩ := g
  revert a b c d
  decide +kernel

theorem act_surjective {g : Row} (hg : g ∈ s4) (y : Fin 4) :
    ∃ i : Fin 4, act g i = y := by
  have check : s4.all (fun r => decide (∀ z : Fin 4, ∃ i : Fin 4, act r i = z)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check g hg) y

theorem s4_nodup : s4.Nodup := by decide +kernel

def parity (g : Row) : Nat :=
  let inv (x y : Fin 4) : Nat := if x > y then 1 else 0
  (inv g.a g.b + inv g.a g.c + inv g.a g.d +
   inv g.b g.c + inv g.b g.d + inv g.c g.d) % 2

def a4 : List Row := s4.filter fun g => parity g == 0

def odd : List Row := s4.filter fun g => parity g == 1

def power (g : Row) : Nat → Row
  | 0 => one
  | n+1 => comp g (power g n)

def order (g : Row) : Nat :=
  if g = one then 1
  else if power g 2 = one then 2
  else if power g 3 = one then 3
  else 4

/-- The order computation finds the least positive exponent and never needs
a fifth power. -/
theorem order_spec {g : Row} (hg : g ∈ s4) :
    0 < order g ∧ order g ≤ 4 ∧ power g (order g) = one ∧
    ∀ j : Nat, 0 < j → j < order g → power g j ≠ one := by
  have check : s4.all (fun r => decide
      (0 < order r ∧ order r ≤ 4 ∧ power r (order r) = one ∧
       ∀ k : Fin (order r), 0 < k.val → power r k.val ≠ one)) = true := by
    decide +kernel
  obtain ⟨h₁, h₂, h₃, h₄⟩ := of_decide_eq_true (List.all_eq_true.mp check g hg)
  exact ⟨h₁, h₂, h₃, fun j hj hj' => h₄ ⟨j, hj'⟩ hj⟩

/-- Index a pairing by the partner of 0, minus 1. If 0 is absent from
the image of the first pair, use its complement (the four letters sum to 6). -/
def pairingImage (g : Row) (i : Fin 3) : Nat :=
  let u := g.a.val
  let v := (act g i.succ).val
  (if u = 0 ∨ v = 0 then u + v else 6 - u - v) - 1

def nu (g : Row) : Nat := pairingImage g 0

/-- Even rows act by translations, odd rows by reflections. -/
theorem pairing_action {g : Row} (hg : g ∈ s4) :
    nu g < 3 ∧ ∀ i : Fin 3,
      pairingImage g i = (nu g + (if parity g = 0 then 1 else 2) * i.val) % 3 := by
  have check : s4.all (fun r => decide (nu r < 3 ∧ ∀ i : Fin 3,
      pairingImage r i = (nu r + (if parity r = 0 then 1 else 2) * i.val) % 3)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check g hg)

/-- The affine law on the three pairings includes the cubic homomorphism
on the even subgroup and inversion by odd permutations. -/
theorem comp_law {g h : Row} (hg : g ∈ s4) (hh : h ∈ s4) :
    comp g h ∈ s4 ∧ parity (comp g h) = (parity g + parity h) % 2 ∧
    nu (comp g h) = (nu g + (if parity g = 0 then 1 else 2) * nu h) % 3 := by
  have cl : comp g h ∈ s4 := by
    apply (mem_s4_iff_injective _).mpr
    intro i j hij
    rw [act_comp, act_comp] at hij
    exact (mem_s4_iff_injective h).mp hh i j ((mem_s4_iff_injective g).mp hg _ _ hij)
  have check : s4.all (fun r => s4.all fun t => decide
      (parity (comp r t) = (parity r + parity t) % 2 ∧
       nu (comp r t) = (nu r + (if parity r = 0 then 1 else 2) * nu t) % 3)) = true := by
    decide +kernel
  exact ⟨cl, of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check g hg) h hh)⟩

def cubicFibre (u : Nat) : List Row := a4.filter fun g => nu g == u

/-- The kernel consists of the identity and the three double transpositions. -/
theorem cubic_kernel : cubicFibre 0 =
    [one, ⟨1, 0, 3, 2⟩, ⟨2, 3, 0, 1⟩, ⟨3, 2, 1, 0⟩] := by decide +kernel

theorem mem_a4 {g : Row} : g ∈ a4 ↔ g ∈ s4 ∧ parity g = 0 := by
  simp [a4]

theorem cubic_hom {g h : Row} (hg : g ∈ a4) (hh : h ∈ a4) :
    comp g h ∈ a4 ∧ nu (comp g h) = (nu g + nu h) % 3 := by
  obtain ⟨sg, pg⟩ := mem_a4.mp hg
  obtain ⟨sh, ph⟩ := mem_a4.mp hh
  obtain ⟨cl, p, n⟩ := comp_law sg sh
  rw [mem_a4]
  simp [cl, p, n, pg, ph]

/-- Written as gh = kg to avoid an arbitrary choice of inverse. -/
theorem odd_inverts {g h k : Row} (hg : g ∈ odd) (hh : h ∈ a4) (hk : k ∈ a4)
    (conj : comp g h = comp k g) : (nu k + nu h) % 3 = 0 := by
  obtain ⟨sg, pg⟩ := List.mem_filter.mp hg
  have eg : parity g = 1 := by simpa using pg
  obtain ⟨sh, _⟩ := mem_a4.mp hh
  obtain ⟨sk, pk⟩ := mem_a4.mp hk
  have eq := (comp_law sg sh).2.2
  rw [conj, (comp_law sk sg).2.2, pk, eg] at eq
  simp only [if_true, Nat.one_mul, Nat.reduceEqDiff, if_false] at eq
  omega

/-- A commutator equation expressed without division, gh = xhg. -/
def IsComm (G : List Row) (x : Row) : Prop :=
  ∃ g ∈ G, ∃ h ∈ G, comp g h = comp x (comp h g)

private theorem comm_even {x : Row} (hx : x ∈ s4) (hc : IsComm s4 x) :
    x ∈ a4 := by
  obtain ⟨g, hg, h, hh, eq⟩ := hc
  obtain ⟨cl, p, _⟩ := comp_law hh hg
  have e := (comp_law hg hh).2.1
  rw [eq, (comp_law hx cl).2.1, p] at e
  have lim : parity x < 2 := Nat.mod_lt _ (by decide)
  exact mem_a4.mpr ⟨hx, by omega⟩

theorem a4_commutators {x : Row} (hx : x ∈ s4) :
    IsComm a4 x ↔ x ∈ cubicFibre 0 := by
  constructor
  · rintro ⟨g, hg, h, hh, eq⟩
    have ax := comm_even hx ⟨g,(mem_a4.mp hg).1,h,(mem_a4.mp hh).1,eq⟩
    obtain ⟨cl, n⟩ := cubic_hom hh hg
    have e := (cubic_hom hg hh).2
    rw [eq, (cubic_hom ax cl).2, n] at e
    have lim := (pairing_action hx).1
    have n0 : nu x = 0 := by omega
    exact List.mem_filter.mpr ⟨ax, by simp [n0]⟩
  · intro hx'
    have check : (cubicFibre 0).all (fun u =>
        a4.any fun g => a4.any fun h => decide (comp g h = comp u (comp h g))) = true := by
      decide +kernel
    have hit := List.all_eq_true.mp check x hx'
    simpa only [List.any_eq_true, decide_eq_true_eq] using hit

theorem s4_commutators {x : Row} (hx : x ∈ s4) :
    IsComm s4 x ↔ x ∈ a4 := by
  refine ⟨comm_even hx, ?_⟩
  intro hx'
  have check : a4.all (fun u =>
      s4.any fun g => s4.any fun h => decide (comp g h = comp u (comp h g))) = true := by
    decide +kernel
  have hit := List.all_eq_true.mp check x hx'
  simpa only [List.any_eq_true, decide_eq_true_eq] using hit

inductive Fibre where
  | full | even | odd | cubic (r : Fin 3)
  deriving DecidableEq

def rows : Fibre → List Row
  | .full => s4
  | .even => a4
  | .odd => odd
  | .cubic r => cubicFibre r.val

theorem rows_mem {f : Fibre} {g : Row} (hg : g ∈ rows f) : g ∈ s4 := by
  cases f with
  | full => exact hg
  | even | odd => exact (List.mem_filter.mp hg).1
  | cubic r => exact (List.mem_filter.mp (List.mem_filter.mp hg).1).1

theorem fibre_sizes : s4.length = 24 ∧ a4.length = 12 ∧ odd.length = 12 ∧
    ∀ r : Fin 3, (cubicFibre r.val).length = 4 := by decide +kernel

/-- Squared magnitudes for the four eligible orders. The last case means
that a character value of that order misses the projective spectrum. -/
def magnitude : Nat → Option Nat
  | 1 => some 4
  | 2 => some 0
  | 3 => some 1
  | 4 => some 2
  | _ => none

def histogram (f : Fibre) : List Nat :=
  [0, 1, 2, 4].map fun y => (rows f).countP fun g => magnitude (order g) == some y

theorem projective_table :
    histogram .even = [3, 8, 0, 1] ∧
    histogram .odd  = [6, 0, 6, 0] ∧
    histogram .full = [9, 8, 6, 1] ∧
    histogram (.cubic 0) = [3, 0, 0, 1] ∧
    histogram (.cubic 1) = [0, 4, 0, 0] ∧
    histogram (.cubic 2) = [0, 4, 0, 0] := by decide +kernel

def matchCount (f : Fibre) (h : Nat) : Nat :=
  (rows f).countP fun g => magnitude (order g) == magnitude h

/-- Absolute inert contributions in sixteenths. The inert side itself
has probability 1/2, and only simultaneous zeros count. -/
theorem inert_sixteenths :
    8 * matchCount .even 2 = 2 * a4.length ∧
    8 * matchCount .full 2 = 3 * s4.length ∧
    8 * matchCount .odd  2 = 4 * odd.length := by decide +kernel

/-- Scaled conditional split coefficients for one character value of order
h. The nonzero entries still require the relative determinant condition. -/
def weight48 (f : Fibre) (h : Nat) : Nat :=
  match f, h with
  | .full, 1 => 1
  | .full, 2 => 18
  | .full, 3 => 8
  | .full, 4 => 6
  | .even, 1 => 2
  | .even, 2 => 12
  | .even, 3 => 16
  | .odd,  2 => 24
  | .odd,  4 => 12
  | .cubic r, 1 => if r = 0 then 6 else 0
  | .cubic r, 2 => if r = 0 then 36 else 0
  | .cubic r, 3 => if r = 0 then 0 else 24
  | _, _ => 0

/-- Exact normalization, without truncated division. At order 2 all
matching magnitudes are zero. At other eligible orders half the signs
agree after restricting to equal determinants. -/
theorem weight48_exact (f : Fibre) (h : Nat) :
    weight48 f h * (rows f).length =
      (if h = 2 then 48 else 24) * matchCount f h := by
  by_cases small : h < 5
  · have check : ∀ i : Fin 5, weight48 f i.val * (rows f).length =
        (if i.val = 2 then 48 else 24) * matchCount f i.val := by
      cases f with
      | cubic r => revert r; decide +kernel
      | _ => decide +kernel
    exact check ⟨h, small⟩
  · obtain ⟨k, rfl⟩ : ∃ k, h = k+5 := ⟨h-5, by omega⟩
    have zero : matchCount f (k+5) = 0 := by
      apply List.countP_eq_zero.mpr
      intro g hg
      obtain ⟨hp, hl, _⟩ := order_spec (rows_mem hg)
      have choices : order g = 1 ∨ order g = 2 ∨ order g = 3 ∨ order g = 4 := by omega
      rcases choices with h | h | h | h <;> simp [h, magnitude]
    rw [zero, Nat.mul_zero]
    cases f <;> simp [weight48]

/-- On a finite fibre, an involution exchanging the two possible signs
makes exactly half the lifts agree. It suffices that the fibre is stable
under the involution and listed without repetitions. -/
theorem sign_halving {α : Type} [DecidableEq α] (xs : List α)
    (flip : α → α) (agree : α → Bool)
    (nd : xs.Nodup) (closed : ∀ x ∈ xs, flip x ∈ xs)
    (inv : ∀ x ∈ xs, flip (flip x) = x)
    (exchange : ∀ x ∈ xs, agree (flip x) = !agree x) :
    2 * xs.countP agree = xs.length := by
  have perm : (xs.map flip).Perm xs := by
    apply List.perm_iff_count.mpr
    intro x
    rw [List.count_eq_countP, List.countP_map]
    by_cases hx : x ∈ xs
    · have h : xs.countP ((fun y => y == x) ∘ flip) = xs.count (flip x) := by
        rw [List.count_eq_countP]
        apply List.countP_congr
        intro z hz
        simp only [Function.comp_apply, beq_iff_eq]
        exact ⟨fun h => (inv z hz).symm.trans (congrArg flip h),
          fun h => (congrArg flip h).trans (inv x hx)⟩
      rw [h, nd.count, nd.count, if_pos hx, if_pos (closed _ hx)]
    · rw [nd.count, if_neg hx]
      apply List.countP_eq_zero.mpr
      intro z hz
      simp only [Function.comp_apply, beq_iff_eq]
      exact fun he => hx (he ▸ closed z hz)
  have heq := perm.countP_eq agree
  rw [List.countP_map] at heq
  have hc : xs.countP (agree ∘ flip) = xs.countP (fun x => decide (¬ agree x = true)) := by
    apply List.countP_congr
    intro x hx
    simp [exchange x hx]
  have sum := List.length_eq_countP_add_countP (l := xs) agree
  rw [← hc, heq] at sum
  omega

/-- Order in the cyclic group of order m, truncated to 0 for orders
exceeding 4. The exponent is represented by 0 ≤ j < m. -/
def smallOrder (m j : Nat) : Nat :=
  if j = 0 then 1
  else if 2*j = m then 2
  else if 3*j = m ∨ 3*j = 2*m then 3
  else if 4*j = m ∨ 4*j = 3*m then 4
  else 0

private theorem multiples {m j : Nat} (hj : j < m) :
    (m ∣ j ↔ j = 0) ∧ (m ∣ 2*j ↔ j = 0 ∨ 2*j = m) ∧
    (m ∣ 3*j ↔ j = 0 ∨ 3*j = m ∨ 3*j = 2*m) ∧
    (m ∣ 4*j ↔ j = 0 ∨ 4*j = m ∨ 2*j = m ∨ 4*j = 3*m) := by
  have split4 (z : Nat) (hz : z < 4*m) :
      m ∣ z ↔ z = 0 ∨ z = m ∨ z = 2*m ∨ z = 3*m := by
    constructor
    · rintro ⟨k, rfl⟩
      rw [Nat.mul_comm 4] at hz
      have hk := Nat.lt_of_mul_lt_mul_left hz
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact Nat.dvd_zero _
      · exact Nat.dvd_refl _
      · exact Nat.dvd_mul_left _ _
      · exact Nat.dvd_mul_left _ _
  rw [split4 j (by omega), split4 (2*j) (by omega), split4 (3*j) (by omega),
    split4 (4*j) (by omega)]
  omega

theorem smallOrder_zero {m j : Nat} (hj : j < m) :
    smallOrder m j = 0 ↔ ¬m ∣ j ∧ ¬m ∣ 2*j ∧ ¬m ∣ 3*j ∧ ¬m ∣ 4*j := by
  obtain ⟨d₁, d₂, d₃, d₄⟩ := multiples hj
  rw [d₁, d₂, d₃, d₄]
  unfold smallOrder
  repeat' split
  all_goals omega

/-- Each nonzero label is exactly the least positive period. -/
theorem smallOrder_spec {m j : Nat} (hj : j < m) (h : Nat) (hh : 1 ≤ h) (hh' : h ≤ 4) :
    smallOrder m j = h ↔ m ∣ h*j ∧ ∀ k : Nat, 1 ≤ k → k < h → ¬ m ∣ k*j := by
  obtain ⟨d₁, d₂, d₃, d₄⟩ := multiples hj
  have choose (k : Nat) (hk : 1 ≤ k) (hk' : k ≤ 4) :
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  constructor
  · intro e
    unfold smallOrder at e
    constructor
    · rcases choose h hh hh' with rfl | rfl | rfl | rfl <;>
        simp only [Nat.one_mul, d₁, d₂, d₃, d₄] <;> (repeat' split at e) <;> omega
    · intro k hk hk'
      rcases choose k hk (by omega) with rfl | rfl | rfl | rfl <;>
        simp only [Nat.one_mul, d₁, d₂, d₃, d₄] <;> (repeat' split at e) <;> omega
  · rintro ⟨per, least⟩
    have l₁ := least 1 (by decide)
    have l₂ := least 2 (by decide)
    have l₃ := least 3 (by decide)
    simp only [Nat.one_mul, d₁, d₂, d₃] at l₁ l₂ l₃
    unfold smallOrder
    rcases choose h hh hh' with rfl | rfl | rfl | rfl <;>
      simp only [Nat.one_mul, d₁, d₂, d₃, d₄] at per <;> (repeat' split) <;> omega

private theorem sum_add (l : List Nat) (f g : Nat → Nat) :
    (l.map fun j => f j + g j).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_point (l : List Nat) (hl : l.Nodup) (k : Nat) (w : Nat → Nat) :
    (l.map fun j => if j = k then w j else 0).sum =
      if k ∈ l then w k else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.sum_cons, ih hl, List.mem_cons]
    by_cases h : a = k
    · subst k; simp [ha]
    · simp [h, Ne.symm h]

private theorem sum_line (m h k : Nat) (hm : 0 < m) (w : Nat → Nat)
    (allowed : (h = 1 ∧ k = 0) ∨ (h = 2 ∧ k = 1) ∨ (h = 3 ∧ k = 1) ∨
      (h = 3 ∧ k = 2) ∨ (h = 4 ∧ k = 1) ∨ (h = 4 ∧ k = 3)) :
    ((List.range m).map fun j => if h*j = k*m then w j else 0).sum =
      if m % h = 0 then w (k*m/h) else 0 := by
  have facts : k*m/h < m ∧ ∀ j, (h*j = k*m ↔ m % h = 0 ∧ j = k*m/h) := by
    rcases allowed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor <;> try intro j
    all_goals omega
  by_cases a : m % h = 0
  · simp only [facts.2, a, true_and, if_true]
    rw [sum_point _ List.nodup_range, if_pos (List.mem_range.mpr facts.1)]
  · simp [facts.2, a, List.map_const', List.sum_replicate_nat]

/-- The six possible contributing exponents, with their actual weights.
This equality is for every positive m, including small m and m divisible
by several of 2,3,4. -/
theorem sum_orders (m : Nat) (hm : 0 < m) (w : Nat → Nat → Nat)
    (hz : ∀ j, w 0 j = 0) :
    ((List.range m).map fun j => w (smallOrder m j) j).sum =
      w 1 0 +
      (if m % 2 = 0 then w 2 (m/2) else 0) +
      (if m % 3 = 0 then w 3 (m/3) else 0) +
      (if m % 3 = 0 then w 3 (2*m/3) else 0) +
      (if m % 4 = 0 then w 4 (m/4) else 0) +
      (if m % 4 = 0 then w 4 (3*m/4) else 0) := by
  let term (h k j : Nat) := if h*j = k*m then w h j else 0
  have point : (List.range m).map (fun j => w (smallOrder m j) j) =
      (List.range m).map (fun j => term 1 0 j + term 2 1 j +
        term 3 1 j + term 3 2 j + term 4 1 j + term 4 3 j) := by
    apply List.map_congr_left
    intro j _
    dsimp only [term, smallOrder, Nat.one_mul, Nat.zero_mul]
    repeat' first | omega | split
    all_goals simp [hz]
  rw [point]
  simp only [sum_add]
  unfold term
  rw [sum_line m 1 0 hm (w 1) (by decide), sum_line m 2 1 hm (w 2) (by decide),
      sum_line m 3 1 hm (w 3) (by decide), sum_line m 3 2 hm (w 3) (by decide),
      sum_line m 4 1 hm (w 4) (by decide), sum_line m 4 3 hm (w 4) (by decide)]
  simp [Nat.mod_one]

/-- The four joint-image models in the mixed comparison. -/
inductive Model where
  | tetra | octa | quadratic | cubic
  deriving DecidableEq

def fibreAt (p : Model) (j : Nat) : Fibre :=
  match p with
  | .tetra => .even
  | .octa => .full
  | .quadratic => if j % 2 = 0 then .even else .odd
  | .cubic => .cubic ⟨j % 3, Nat.mod_lt _ (by decide)⟩

def zeroTerm (p : Model) (h j : Nat) : Nat :=
  if h = 2 then weight48 (fibreAt p j) h else 0

def nonzeroTerm (p : Model) (h j : Nat) : Nat :=
  if h = 2 then 0 else weight48 (fibreAt p j) h

/-- The conditional split probability from simultaneous zeros is
zero48 / (48m). -/
def zero48 (p : Model) (m : Nat) : Nat :=
  ((List.range m).map fun j => zeroTerm p (smallOrder m j) j).sum

/-- The additional conditional split coefficient, before the relative
determinant restriction, is nonzero48 / (48m). -/
def nonzero48 (p : Model) (m : Nat) : Nat :=
  ((List.range m).map fun j => nonzeroTerm p (smallOrder m j) j).sum

private theorem zero_sum (p : Model) (m : Nat) (hm : 0 < m) :
    zero48 p m = if m % 2 = 0 then weight48 (fibreAt p (m/2)) 2 else 0 := by
  unfold zero48
  rw [sum_orders m hm (zeroTerm p) (by intro j; rfl)]
  simp [zeroTerm]

private theorem nonzero_sum (p : Model) (m : Nat) (hm : 0 < m) :
    nonzero48 p m = weight48 (fibreAt p 0) 1 +
      (if m % 3 = 0 then weight48 (fibreAt p (m/3)) 3 else 0) +
      (if m % 3 = 0 then weight48 (fibreAt p (2*m/3)) 3 else 0) +
      (if m % 4 = 0 then weight48 (fibreAt p (m/4)) 4 else 0) +
      (if m % 4 = 0 then weight48 (fibreAt p (3*m/4)) 4 else 0) := by
  unfold nonzero48
  have h0 (j : Nat) : nonzeroTerm p 0 j = 0 := by
    unfold nonzeroTerm
    cases fibreAt p j <;> rfl
  rw [sum_orders m hm (nonzeroTerm p) h0]
  simp [nonzeroTerm]

theorem tetra_totals (m : Nat) (hm : 0 < m) :
    zero48 .tetra m = (if m % 2 = 0 then 12 else 0) ∧
    nonzero48 .tetra m = 2 + (if m % 3 = 0 then 32 else 0) := by
  rw [zero_sum _ _ hm, nonzero_sum _ _ hm]
  simp [fibreAt, weight48]
  split <;> rfl

theorem octa_totals (m : Nat) (hm : 0 < m) :
    zero48 .octa m = (if m % 2 = 0 then 18 else 0) ∧
    nonzero48 .octa m = 1 + (if m % 3 = 0 then 16 else 0) +
      (if m % 4 = 0 then 12 else 0) := by
  rw [zero_sum _ _ hm, nonzero_sum _ _ hm]
  simp [fibreAt, weight48]
  split <;> split <;> rfl

theorem quadratic_totals (m : Nat) (hm : 0 < m) (he : m % 2 = 0) :
    zero48 .quadratic m = (if m % 4 = 2 then 24 else 12) ∧
    nonzero48 .quadratic m = 2 + (if m % 3 = 0 then 32 else 0) +
      (if m % 8 = 4 then 24 else 0) := by
  rw [zero_sum _ _ hm, nonzero_sum _ _ hm]
  simp [fibreAt, he]
  constructor
  · split <;> split <;> first | rfl | omega
  · have fourth :
        (if m % 4 = 0 then weight48 (if m/4 % 2 = 0 then .even else .odd) 4 else 0) +
        (if m % 4 = 0 then weight48 (if 3*m/4 % 2 = 0 then .even else .odd) 4 else 0) =
        (if m % 8 = 4 then 24 else 0) := by
      by_cases h : m % 4 = 0
      · by_cases h' : m % 8 = 4
        · have u : m/4 % 2 ≠ 0 := by omega
          have v : 3*m/4 % 2 ≠ 0 := by omega
          simp [h, h', u, v, weight48]
        · have u : m/4 % 2 = 0 := by omega
          have v : 3*m/4 % 2 = 0 := by omega
          simp [h, h', u, v, weight48]
      · have u : m % 8 ≠ 4 := by omega
        simp [h, u]
    rw [Nat.add_assoc (_ + _ + _), fourth]
    by_cases ht : m % 3 = 0
    · have h₁ : m / 3 % 2 = 0 := by omega
      have h₂ : 2*m / 3 % 2 = 0 := by omega
      simp [ht, h₁, h₂, weight48]
    · simp [ht, weight48]

theorem cubic_totals (m : Nat) (hm : 0 < m) (ht : m % 3 = 0) :
    zero48 .cubic m = (if m % 2 = 0 then 36 else 0) ∧
    nonzero48 .cubic m = 6 + (if m % 9 = 0 then 0 else 48) := by
  rw [zero_sum _ _ hm, nonzero_sum _ _ hm]
  simp [fibreAt, weight48, Fin.ext_iff, ht]
  constructor
  · by_cases he : m % 2 = 0
    · have e : m/2 % 3 = 0 := by omega
      simp [he, e]
    · simp [he]
  · have first : (m/3 % 3 = 0) ↔ m % 9 = 0 := by omega
    have second : (2*m/3 % 3 = 0) ↔ m % 9 = 0 := by omega
    simp only [first, second]
    split <;> rfl

end TraceComparison.Projective
