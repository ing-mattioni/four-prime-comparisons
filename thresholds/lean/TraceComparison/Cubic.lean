import Std

/-!
# An exact two-dimensional comparison on GL₂(F₃)

All matrix entries in the source are represented by their least nonnegative
residue. In the target we use the formal basis 1, r, with r² = -2. For the
octahedral representation we store **four times** the actual matrix, so all
operations, including the homomorphism test, use integers.
-/
namespace TraceComparison.Cubic

structure Mat (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq, Repr

def det3 (g : Mat Nat) : Nat := (g.a * g.d + 2 * g.b * g.c) % 3

def mul3 (g h : Mat Nat) : Mat Nat :=
  ⟨(g.a*h.a + g.b*h.c)%3, (g.a*h.b + g.b*h.d)%3,
   (g.c*h.a + g.d*h.c)%3, (g.c*h.b + g.d*h.d)%3⟩

def one3 : Mat Nat := ⟨1,0,0,1⟩
def negOne3 : Mat Nat := ⟨2,0,0,2⟩

def gl : List (Mat Nat) :=
  let v := List.range 3
  (v.flatMap fun a => v.flatMap fun b => v.flatMap fun c =>
    v.map fun d => Mat.mk a b c d).filter fun g => det3 g != 0

theorem mem_gl (g : Mat Nat) : g ∈ gl ↔
    g.a < 3 ∧ g.b < 3 ∧ g.c < 3 ∧ g.d < 3 ∧ det3 g ≠ 0 := by
  rcases g with ⟨a,b,c,d⟩
  simp [gl, List.mem_flatMap, and_assoc, and_left_comm, and_comm]

theorem gl_length : gl.length = 48 := by decide +kernel

theorem gl_nodup : gl.Nodup := by decide +kernel

/-! ### Source group laws -/

private theorem reduce_left (a b c d : Nat) :
    ((a%3) * b + (c%3) * d)%3 = (a*b + c*d)%3 := by
  rw [Nat.add_mod, Nat.mod_mul_mod, Nat.mod_mul_mod, ← Nat.add_mod]

private theorem reduce_right (a b c d : Nat) :
    (a * (b%3) + c * (d%3))%3 = (a*b + c*d)%3 := by
  rw [Nat.add_mod, Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.add_mod]

theorem mul3_assoc (g h k : Mat Nat) :
    mul3 (mul3 g h) k = mul3 g (mul3 h k) := by
  simp only [mul3, reduce_left, reduce_right, Mat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply congrArg (· % 3) <;> grind

theorem mul3_mem {g h : Mat Nat} (hg : g ∈ gl) (hh : h ∈ gl) : mul3 g h ∈ gl := by
  have H : gl.all (fun a => gl.all fun b => det3 (mul3 a b) != 0) = true := by
    decide +kernel
  have hn := List.all_eq_true.mp (List.all_eq_true.mp H g hg) h hh
  refine (mem_gl _).mpr ⟨?_, ?_, ?_, ?_, by simpa using hn⟩ <;>
    exact Nat.mod_lt _ (by decide)

theorem one3_mem : one3 ∈ gl := by decide +kernel

theorem mul3_id (g : Mat Nat) (hg : g ∈ gl) : mul3 g one3 = g ∧ mul3 one3 g = g := by
  have H : gl.all (fun a => decide (mul3 a one3 = a ∧ mul3 one3 a = a)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H g hg)

/-- The determinant in F₃ is its own inverse. -/
def inv3 (g : Mat Nat) : Mat Nat :=
  let d := det3 g
  ⟨d*g.d%3, 2*d*g.b%3, 2*d*g.c%3, d*g.a%3⟩

theorem inverse_laws (g : Mat Nat) (hg : g ∈ gl) :
    inv3 g ∈ gl ∧ mul3 g (inv3 g) = one3 ∧ mul3 (inv3 g) g = one3 := by
  have H : gl.all (fun a => decide (inv3 a ∈ gl ∧ mul3 a (inv3 a) = one3 ∧
      mul3 (inv3 a) a = one3)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H g hg)

/-! ### The quotient via the three partitions into pairs -/

/-- The four lines of F₃² in the order (1,0), (0,1), (1,1), (1,2). -/
def line (x y : Nat) : Nat :=
  if x % 3 = 0 then 1 else if y % 3 = 0 then 0 else if x % 3 = y % 3 then 2 else 3

def projective (g : Mat Nat) (i : Nat) : Nat :=
  match i with
  | 0 => line g.a g.c
  | 1 => line g.b g.d
  | 2 => line (g.a + g.b) (g.c + g.d)
  | _ => line (g.a + 2*g.b) (g.c + 2*g.d)

/-- A partition is indexed by the partner of line 0. For a pair {i,j},
    i XOR j is this index for both the pair and its complement. -/
def pairing (g : Mat Nat) (i : Nat) : Nat := projective g 0 ^^^ projective g i

def delta (i j : Nat) : Int := if i = j then 1 else 0

/-- Action in the basis e₁−e₃, e₂−e₃ of the sum-zero plane. -/
def dihedral (g : Mat Nat) : Mat Int :=
  let x := pairing g 1
  let y := pairing g 2
  let z := pairing g 3
  ⟨delta x 1 - delta z 1, delta y 1 - delta z 1,
   delta x 2 - delta z 2, delta y 2 - delta z 2⟩

def mulD (g h : Mat Int) : Mat Int :=
  ⟨g.a*h.a + g.b*h.c, g.a*h.b + g.b*h.d,
   g.c*h.a + g.d*h.c, g.c*h.b + g.d*h.d⟩

/-! ### The octahedral lift via the Hurwitz units -/

structure Quad where
  x : Int
  y : Int
  deriving DecidableEq, Repr

def Quad.plus (u v : Quad) : Quad := ⟨u.x + v.x, u.y + v.y⟩

def Quad.times (u v : Quad) : Quad :=
  ⟨u.x*v.x - 2*u.y*v.y, u.x*v.y + u.y*v.x⟩

def Quad.scale (n : Int) (u : Quad) : Quad := ⟨n*u.x, n*u.y⟩

def Quad.normSq (u : Quad) : Int := u.x*u.x + 2*u.y*u.y

def mulO (g h : Mat Quad) : Mat Quad :=
  ⟨(g.a.times h.a).plus (g.b.times h.c), (g.a.times h.b).plus (g.b.times h.d),
   (g.c.times h.a).plus (g.d.times h.c), (g.c.times h.b).plus (g.d.times h.d)⟩

def scaleO (n : Int) (g : Mat Quad) : Mat Quad :=
  ⟨g.a.scale n, g.b.scale n, g.c.scale n, g.d.scale n⟩

/-- Lift a doubled coordinate of a Hurwitz unit. Either all four are
    ±1, or one is ±2 and the other three are zero. -/
def liftCoord (allOdd : Bool) (x : Nat) : Int :=
  if x = 0 then 0 else if allOdd then (if x = 1 then 1 else -1)
  else (if x = 1 then -2 else 2)

/-- Twice the unit lifting an SL₂(F₃) matrix. The quaternion basis i,j
    reduces to (0,1,2,0), (1,1,1,2) in row-major order. Over the target
    field we realize i,j by (0,1,-1,0), (1,r,r,-1), with k = ij. -/
def hurwitz2 (h : Mat Nat) : Mat Quad :=
  let a := (h.a + h.d) % 3
  let b := (h.b + 2*h.c) % 3
  let c := (h.d + 2*(h.a + h.b + h.c)) % 3
  let d := (h.b + h.c + 2*h.a + h.d) % 3
  let u := liftCoord (a != 0 && b != 0 && c != 0 && d != 0)
  ⟨⟨u a + u c, u d⟩, ⟨u b - u d, u c⟩, ⟨-u b - u d, u c⟩, ⟨u a - u c, -u d⟩⟩

/-- Four times the matrix. The involution diag(1,-1) lifts to r(j+k)/2. -/
def oct4 (g : Mat Nat) : Mat Quad :=
  if det3 g = 1 then scaleO 2 (hurwitz2 g)
  else mulO (hurwitz2 (mul3 g ⟨1,0,0,2⟩)) ⟨⟨-2,1⟩, ⟨-2,-1⟩, ⟨-2,-1⟩, ⟨2,-1⟩⟩

def trD (g : Mat Nat) : Int := (dihedral g).a + (dihedral g).d
def trO4 (g : Mat Nat) : Quad := (oct4 g).a.plus (oct4 g).d

def agree (g : Mat Nat) : Bool := decide (trO4 g = ⟨4 * trD g, 0⟩)
def magD16 (g : Mat Nat) : Int := 16 * trD g * trD g
def magO16 (g : Mat Nat) : Int := (trO4 g).normSq

theorem trace_counts :
    gl.countP agree = 21 ∧ gl.countP (fun g => !agree g) = 27 := by decide +kernel

theorem magnitude_counts :
    gl.countP (fun g => magD16 g > magO16 g) = 6 ∧
    gl.countP (fun g => magD16 g < magO16 g) = 12 ∧
    gl.countP (fun g => magD16 g != magO16 g) = 18 := by decide +kernel

/-! ### Projective types, faithful image and the exact comparison table -/

inductive Shape where
  | identity | transposition | doubleTransposition | three | four
  deriving BEq, DecidableEq, Repr

def lines : List Nat := [0,1,2,3]

/-- On four letters the fixed-point count distinguishes all types
    except (2,2) and (4). The former has square equal to the identity. -/
def shape (g : Mat Nat) : Shape :=
  match lines.countP (fun i => projective g i == i) with
  | 4 => .identity
  | 2 => .transposition
  | 1 => .three
  | _ => if lines.all (fun i => projective g (projective g i) == i)
          then .doubleTransposition else .four

theorem permutation_images (g : Mat Nat) (hg : g ∈ gl) :
    (lines.map (projective g)).Nodup ∧ (lines.map (projective g)).all (· < 4) = true ∧
    ([1,2,3].map (pairing g)).Nodup ∧
    ([1,2,3].map (pairing g)).all (fun i => 1 ≤ i ∧ i ≤ 3) = true := by
  have H : gl.all (fun a => decide (
      (lines.map (projective a)).Nodup ∧ (lines.map (projective a)).all (· < 4) = true ∧
      ([1,2,3].map (pairing a)).Nodup ∧
      ([1,2,3].map (pairing a)).all (fun i => 1 ≤ i ∧ i ≤ 3) = true)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H g hg)

theorem image_sizes :
    (gl.map (fun g => lines.map (projective g))).eraseDups.length = 24 ∧
    (gl.map dihedral).eraseDups.length = 6 := by decide +kernel

theorem oct4_nodup : (gl.map oct4).Nodup := by decide +kernel

theorem oct4_injective {g h : Mat Nat} (hg : g ∈ gl) (hh : h ∈ gl)
    (e : oct4 g = oct4 h) : g = h := by
  have E := List.pairwise_iff_getElem.mp (List.pairwise_map.mp oct4_nodup)
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hg
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hh
  have hij : i = j := by
    have H₁ : ¬ i < j := fun lt => E i j hi hj lt e
    have H₂ : ¬ j < i := fun lt => E j i hj hi lt e.symm
    omega
  subst j
  rfl

theorem four_cycle_fourth_power (g : Mat Nat) (hg : g ∈ gl) (hs : shape g = .four) :
    mul3 (mul3 g g) (mul3 g g) = negOne3 := by
  have H : gl.all (fun a =>
      decide (shape a = .four → mul3 (mul3 a a) (mul3 a a) = negOne3)) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp H g hg)) hs

/-- Total lifts, equal traces, larger dihedral magnitude, larger octahedral magnitude. -/
def row (s : Shape) : Nat × Nat × Nat × Nat :=
  let l := gl.filter (fun g => shape g == s)
  (l.length, l.countP agree, l.countP (fun g => magD16 g > magO16 g),
    l.countP (fun g => magD16 g < magO16 g))

theorem comparison_table :
    row .identity = (2, 1, 0, 0) ∧ row .transposition = (12, 12, 0, 0) ∧
    row .doubleTransposition = (6, 0, 6, 0) ∧ row .three = (16, 8, 0, 0) ∧
    row .four = (12, 0, 0, 12) := by decide +kernel

/-- The two squared character norms and both coordinates of the cross sum.
    The group order is 48, and the octahedral trace carries a factor of 4. -/
theorem character_sums :
    (gl.map fun g => trD g * trD g).sum = 48 ∧
    (gl.map magO16).sum = 16 * 48 ∧
    (gl.map fun g => trD g * (trO4 g).x).sum = 0 ∧
    (gl.map fun g => trD g * (trO4 g).y).sum = 0 := by decide +kernel

/-! ### A generation criterion for the linear image

We only assume multiplicative closure. For any lift x of a 4-cycle and lift y
of a 3-cycle, the three projective conjugates of x by powers of y, and their
inverses, give the six 4-cycles. Including both signs recovers two fixed
generators A and B. Finally six explicit cosets of the powers of A cover gl.
-/

private def A : Mat Nat := ⟨0,1,1,1⟩
private def B : Mat Nat := ⟨0,1,1,2⟩

private def bothSigns (l : List (Mat Nat)) : List (Mat Nat) :=
  l ++ l.map (mul3 negOne3)

private def seeds (x y : Mat Nat) : List (Mat Nat) :=
  let u := mul3 x (mul3 x x)
  let v := mul3 y y
  bothSigns [x, u, mul3 y (mul3 x v), mul3 y (mul3 u v),
    mul3 v (mul3 x y), mul3 v (mul3 u y)]

private theorem seeds_cover (x y : Mat Nat) (hx : x ∈ gl) (hy : y ∈ gl)
    (sx : shape x = .four) (sy : shape y = .three) :
    A ∈ seeds x y ∧ B ∈ seeds x y := by
  have H : (gl.filter (fun a => decide (shape a = .four))).all
      (fun a => (gl.filter (fun b => decide (shape b = .three))).all
        (fun b => decide (A ∈ seeds a b ∧ B ∈ seeds a b))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp H x
    (List.mem_filter.mpr ⟨hx, decide_eq_true sx⟩)) y (List.mem_filter.mpr ⟨hy, decide_eq_true sy⟩))

private def powers : List (Mat Nat) :=
  bothSigns [one3, A, mul3 A A, mul3 A (mul3 A A)]

private def reps : List (Mat Nat) :=
  [one3, B, mul3 B A, mul3 B (mul3 A A), mul3 B (mul3 A (mul3 A A)), mul3 B B]

private theorem coset_cover (g : Mat Nat) (hg : g ∈ gl) :
    g ∈ powers.flatMap (fun x => reps.map (mul3 x)) := by
  have H : gl.all (fun a =>
      decide (a ∈ powers.flatMap (fun x => reps.map (mul3 x)))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H g hg)

private theorem signs_closed {P : Mat Nat → Prop} (hc : ∀ a b, P a → P b → P (mul3 a b))
    (hn : P negOne3) {l : List (Mat Nat)} (hl : ∀ a ∈ l, P a) :
    ∀ a ∈ bothSigns l, P a := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hl a h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  exact hc _ _ hn (hl _ hb)

/-- A subgroup containing lifts of a 4-cycle and a 3-cycle is all of GL₂(F₃). -/
theorem full_image_of_cycles {P : Mat Nat → Prop}
    (hc : ∀ a b, P a → P b → P (mul3 a b))
    {x y : Mat Nat} (hx : x ∈ gl) (hy : y ∈ gl)
    (sx : shape x = .four) (sy : shape y = .three)
    (px : P x) (py : P y) : ∀ g ∈ gl, P g := by
  have hn : P negOne3 := by
    rw [← four_cycle_fourth_power x hx sx]
    exact hc _ _ (hc _ _ px px) (hc _ _ px px)
  have hi : P one3 := by
    have e : mul3 negOne3 negOne3 = one3 := by decide +kernel
    rw [← e]
    exact hc _ _ hn hn
  have hs : ∀ a ∈ seeds x y, P a := by
    apply signs_closed hc hn
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' first | assumption | constructor | apply hc
  obtain ⟨hA,hB⟩ := seeds_cover x y hx hy sx sy
  have pa := hs A hA
  have pb := hs B hB
  have hp : ∀ a ∈ powers, P a := by
    apply signs_closed hc hn
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' first | assumption | constructor | apply hc
  have hr : ∀ a ∈ reps, P a := by
    simp only [reps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' first | assumption | constructor | apply hc
  intro g hg
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp (coset_cover g hg)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact hc _ _ (hp _ ha) (hr _ hb)

/-! ### Multiplicativity and determinants -/

def sign (g : Mat Nat) : Int := if det3 g = 1 then 1 else -1

def detD (g : Mat Int) : Int := g.a*g.d - g.b*g.c

def detO (g : Mat Quad) : Quad := (g.a.times g.d).plus ((g.b.times g.c).scale (-1))

theorem common_determinant (g : Mat Nat) (hg : g ∈ gl) :
    detD (dihedral g) = sign g ∧ detO (oct4 g) = ⟨16 * sign g, 0⟩ := by
  have H : gl.all (fun a =>
      decide (detD (dihedral a) = sign a ∧ detO (oct4 a) = ⟨16 * sign a, 0⟩)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H g hg)

theorem identity_images :
    dihedral one3 = ⟨1, 0, 0, 1⟩ ∧
    oct4 one3 = ⟨⟨4,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨4,0⟩⟩ := by decide +kernel

private theorem mulD_assoc (a b c : Mat Int) :
    mulD (mulD a b) c = mulD a (mulD b c) := by
  simp only [mulD, Mat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

private theorem mulO_assoc (a b c : Mat Quad) :
    mulO (mulO a b) c = mulO a (mulO b c) := by
  simp only [mulO, Quad.plus, Quad.times, Mat.mk.injEq, Quad.mk.injEq]
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩ <;> grind

private theorem scaleO_mul (a b : Mat Quad) :
    mulO (scaleO 4 a) b = scaleO 4 (mulO a b) ∧
    mulO a (scaleO 4 b) = scaleO 4 (mulO a b) := by
  simp only [mulO, scaleO, Quad.scale, Quad.plus, Quad.times, Mat.mk.injEq, Quad.mk.injEq]
  constructor <;> refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩ <;> grind

private theorem cancel_scaleO (a b : Mat Quad) (h : scaleO 4 a = scaleO 4 b) : a = b := by
  rcases a with ⟨⟨_,_⟩, ⟨_,_⟩, ⟨_,_⟩, ⟨_,_⟩⟩
  rcases b with ⟨⟨_,_⟩, ⟨_,_⟩, ⟨_,_⟩, ⟨_,_⟩⟩
  simp only [scaleO, Quad.scale, Mat.mk.injEq, Quad.mk.injEq] at *
  omega

/-- Right multiplication by x intertwines the two matrix models with their
    respective images. We include membership for the closure argument. -/
private def respects (x : Mat Nat) : Prop :=
  x ∈ gl ∧ ∀ g ∈ gl,
    mulD (dihedral g) (dihedral x) = dihedral (mul3 g x) ∧
    mulO (oct4 g) (oct4 x) = scaleO 4 (oct4 (mul3 g x))

private theorem respects_closed (x y : Mat Nat) (hx : respects x) (hy : respects y) :
    respects (mul3 x y) := by
  refine ⟨mul3_mem hx.1 hy.1, ?_⟩
  intro g hg
  obtain ⟨d₁,o₁⟩ := hx.2 g hg
  obtain ⟨d₂,o₂⟩ := hy.2 (mul3 g x) (mul3_mem hg hx.1)
  obtain ⟨d₃,o₃⟩ := hy.2 x hx.1
  constructor
  · rw [← d₃, ← mulD_assoc, d₁, d₂, mul3_assoc]
  · apply cancel_scaleO
    rw [← (scaleO_mul _ _).2, ← o₃, ← mulO_assoc, o₁, (scaleO_mul _ _).1, o₂, mul3_assoc]

private def Y : Mat Nat := ⟨1,1,0,1⟩

private theorem respects_all (x : Mat Nat) (hx : x ∈ gl) : respects x := by
  refine full_image_of_cycles respects_closed (x := A) (y := Y)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ?_ ?_ x hx
  · have H : gl.all (fun a => decide (
        mulD (dihedral a) (dihedral A) = dihedral (mul3 a A) ∧
        mulO (oct4 a) (oct4 A) = scaleO 4 (oct4 (mul3 a A)))) = true := by
      decide +kernel
    exact ⟨by decide +kernel, fun a ha => of_decide_eq_true (List.all_eq_true.mp H a ha)⟩
  · have H : gl.all (fun a => decide (
        mulD (dihedral a) (dihedral Y) = dihedral (mul3 a Y) ∧
        mulO (oct4 a) (oct4 Y) = scaleO 4 (oct4 (mul3 a Y)))) = true := by
      decide +kernel
    exact ⟨by decide +kernel, fun a ha => of_decide_eq_true (List.all_eq_true.mp H a ha)⟩

theorem dihedral_mul (g h : Mat Nat) (hg : g ∈ gl) (hh : h ∈ gl) :
    mulD (dihedral g) (dihedral h) = dihedral (mul3 g h) :=
  ((respects_all h hh).2 g hg).1

theorem oct4_mul (g h : Mat Nat) (hg : g ∈ gl) (hh : h ∈ gl) :
    mulO (oct4 g) (oct4 h) = scaleO 4 (oct4 (mul3 g h)) :=
  ((respects_all h hh).2 g hg).2

/-! ### Recovering the character values from residue data -/

/-- The unscaled characters from projective type and the trace in F₃.
    In the nonzero cases the residue t is 1 or 2. -/
def traceTable (s : Shape) (t : Nat) : Int × Quad :=
  match s with
  | .identity => (2, ⟨if t = 1 then -2 else 2, 0⟩)
  | .transposition => (0, ⟨0,0⟩)
  | .doubleTransposition => (2, ⟨0,0⟩)
  | .three => (-1, ⟨if t = 1 then 1 else -1, 0⟩)
  | .four => (0, ⟨0, if t = 1 then 1 else -1⟩)

def residueTable (g : Mat Nat) := traceTable (shape g) ((g.a + g.d)%3)

theorem trace_rule (g : Mat Nat) (hg : g ∈ gl) :
    trD g = (residueTable g).1 ∧ trO4 g = (residueTable g).2.scale 4 := by
  have H : gl.all (fun a => decide (trD a = (residueTable a).1 ∧
      trO4 a = (residueTable a).2.scale 4)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H g hg)

theorem projective_sign (g : Mat Nat) (hg : g ∈ gl) :
    sign g = (if shape g = .transposition ∨ shape g = .four then -1 else 1) := by
  have H : gl.all (fun a => decide (sign a =
      (if shape a = .transposition ∨ shape a = .four then -1 else 1))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H g hg)

def scalar (m : Mat Quad) : Prop := m.a = m.d ∧ m.b = ⟨0,0⟩ ∧ m.c = ⟨0,0⟩

instance (m : Mat Quad) : Decidable (scalar m) := by unfold scalar; infer_instance

theorem projective_kernel (g : Mat Nat) (hg : g ∈ gl) :
    scalar (oct4 g) ↔ g = one3 ∨ g = negOne3 := by
  have H : gl.all (fun a => decide (
      scalar (oct4 a) ↔ a = one3 ∨ a = negOne3)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H g hg)

/-! ### The quartic 3-division polynomial of y² = x³ − x − 1

Coefficients are stored in descending order over the residue ring Fin p.
A factorization of a degree-four polynomial has degree pattern 1+3 or 2+2
up to swapping the factors. We test every coefficient, without monic
normalization. In the mod 7 factorization the cubic has no root.
-/

abbrev Coeff4 (p : Nat) := Fin p × Fin p × Fin p × Fin p × Fin p

def psi3 (p : Nat) [NeZero p] : Coeff4 p := (3, 0, 0 - 6, 0 - 12, 0 - 1)

def linearCubic {p : Nat} [NeZero p] (a b c d e f : Fin p) : Coeff4 p :=
  (a*c, a*d+b*c, a*e+b*d, a*f+b*e, b*f)

def quadraticProduct {p : Nat} [NeZero p] (a b c d e f : Fin p) : Coeff4 p :=
  (a*d, a*e+b*d, a*f+b*e+c*d, b*f+c*e, c*f)

/-- The leading and constant coefficients prune the search, leaving both
    middle coefficients completely unrestricted. -/
private theorem impossible_products :
    ∀ a b c f : Fin 5, a*c = 3 → b*f = 4 → ∀ d e : Fin 5,
      linearCubic a b c d e f ≠ psi3 5 ∧
      quadraticProduct a d b c e f ≠ psi3 5 := by decide +kernel

theorem psi3_mod_five (a b c d e f : Fin 5) :
    linearCubic a b c d e f ≠ psi3 5 ∧ quadraticProduct a b c d e f ≠ psi3 5 := by
  constructor
  · intro h
    have H := impossible_products a b c f (congrArg Prod.fst h)
      (congrArg (fun q => q.2.2.2.2) h) d e
    exact H.1 h
  · intro h
    have H := impossible_products a c d f (congrArg Prod.fst h)
      (congrArg (fun q => q.2.2.2.2) h) b e
    exact H.2 h

theorem psi3_mod_seven :
    psi3 7 = linearCubic 3 9 1 (0 - 3) 0 3 ∧
    ∀ x : Fin 7, x*x*x - 3*x*x + 3 ≠ 0 := by decide +kernel

end TraceComparison.Cubic
