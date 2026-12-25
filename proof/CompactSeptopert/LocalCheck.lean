module

public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Local charts: the checker

This file has only definitions. `LocalSound.lean` proves that the test is correct.

**Charts.** A chart gives a view `n(x)` and a quaternion `q + u(x)`, for `x = (s, x₁, x₂, a, b)`. Here `n` and `u` are lists of terms, each a
monomial in `x` times an integer vector, and `q` is a natural number.

**Boxes.** Coordinate `i` of `x` is in `[lo i, hi i] / den i`; `den i` is fixed in a chart.

**Leaves.** For each power `e = 0, 1, 2, …` of `s` there is a list of contacts: inner vertex `i`, outer vertex `j`, vector `c`. The vectors of each list have
the sum 0. The conditions are polynomial inequalities on the box:

* the support of the direction `n × c` is at the vertex `j`;
* `∑ s ^ e c · ((N v_i - D v_j) × n) ≥ l₀ g + l₁ r g`, where `N / D` is the rotation, `g ≥ 0` is the condition of the cell for the mirror `(1, 0, -1)`, and `r` is
  a power of `x₂`.

**Kernel arithmetic.** On a box write `den x = (lo + hi y) / (1 + y)` with `y ≥ 0`. A polynomial `F(x)` of degree `d` (in each variable), times `(den (1 + y)) ^ d`, is a
polynomial in `y`; its coefficients are positive multiples of the Bernstein coefficients of `F`. If they are not negative then `F ≥ 0` on the box. To find all
of them it is enough to compute one value: at `y i = 2 ^ (b * stride i)` the coefficients are the digits of the value in the base `2 ^ b`. So the checker evaluates
the polynomials at `lo + hi y` with large integers `y`, adds `2 ^ (b - 1)` to each digit, and tests the leading binary digits.
-/

namespace CompactSeptopert.Local

/-- Five numbers, one for each of the variables `s`, `x₁`, `x₂`, `a`, `b`. -/
structure V5 (α : Type) where
  (x0 x1 x2 x3 x4 : α)

/-- Exponents or degrees. -/
abbrev Deg := V5 Nat

def Deg.add (d e : Deg) : Deg :=
  ⟨Nat.add d.x0 e.x0, Nat.add d.x1 e.x1, Nat.add d.x2 e.x2, Nat.add d.x3 e.x3, Nat.add d.x4 e.x4⟩
def Deg.sub (d e : Deg) : Deg :=
  ⟨Nat.sub d.x0 e.x0, Nat.sub d.x1 e.x1, Nat.sub d.x2 e.x2, Nat.sub d.x3 e.x3, Nat.sub d.x4 e.x4⟩
def Deg.le (d e : Deg) : Bool :=
  Nat.ble d.x0 e.x0 && (Nat.ble d.x1 e.x1 && (Nat.ble d.x2 e.x2 && (Nat.ble d.x3 e.x3 && Nat.ble d.x4 e.x4)))
/-- `e` times the first variable. -/
def Deg.s (e : Nat) : Deg := ⟨e, 0, 0, 0, 0⟩
/-- `r` times the third variable. -/
def Deg.r (r : Nat) : Deg := ⟨0, 0, r, 0, 0⟩

/-- A monomial times a vector. -/
structure Term where
  e : Deg
  (v0 v1 v2 : Int)

/-- A monomial times a number. -/
structure STerm where
  e : Deg
  c : Int

/-- The vector `c` at the inner vertex `i` and the outer vertex `j`. -/
structure Contact where
  (i j : Nat)
  (c0 c1 c2 : Int)

structure Chart where
  /-- The view. -/
  n : List Term
  /-- The vector part of the quaternion. -/
  u : List Term
  /-- The scalar part of the quaternion. -/
  q : Nat
  /-- The degrees of `n` and `u`. -/
  (dn du : Deg)
  /-- The rotation is `0` where `x₂ ^ r = 0`. (`r` is 0 or 1.) -/
  r : Nat
  /-- Inequalities `L ≥ 0` for the chamber of the views. -/
  cham : List (List STerm)
  /-- The degree of these inequalities. -/
  dc : Deg
  /-- The denominators of the coordinates. -/
  den : V5 Nat
  /-- Bounds for the numerators and denominators. -/
  B : V5 Nat
  /-- The degree of the inequality. -/
  d : Deg
  /-- The largest power of `s` for a contact. -/
  E : Nat
  /-- The digits for the inequality have `b + cb` binary digits, those for the supports `bs + cb`, if the numbers in the leaf are at most `2 ^ cb`; those
  for the chamber have `bc`. -/
  (b bs bc : Nat)
  /-- The multipliers are used. -/
  mir : Bool

/-- The certificate for a chart. -/
inductive Tree where
  /-- Split the box in the middle of variable `i`. -/
  | split (i : Nat) (l r : Tree)
  /-- A leaf: the size `cb` of its numbers, the multipliers, and the contacts for each power of `s`. -/
  | leaf (cb l0 l1 : Nat) (c : List (List Contact))
  /-- The views are not in the chamber: the inequality `k` is false. It is strict because of variable `i`. -/
  | out (k i : Nat)

/-! ## Arithmetic -/

/-- `x ^ k`. -/
def pw (x : Int) (k : Nat) : Int :=
  match k with
  | 0 => 1
  | .succ k => Nat.rec x (fun _ y => Int.mul y x) k

/-- `x ^ e w ^ (d - e)`. -/
def fac (x w : Int) (d e : Nat) : Int := Int.mul (pw x e) (pw w (Nat.sub d e))

/-- A monomial, made homogeneous of degree `d`. -/
def hom (x w : V5 Int) (d e : Deg) : Int :=
  Int.mul (Int.mul (Int.mul (Int.mul (fac x.x0 w.x0 d.x0 e.x0) (fac x.x1 w.x1 d.x1 e.x1)) (fac x.x2 w.x2 d.x2 e.x2)) (fac x.x3 w.x3 d.x3 e.x3))
    (fac x.x4 w.x4 d.x4 e.x4)

/-- One of the three coordinates of a term. -/
def Term.v (t : Term) (k : Nat) : Int := match k with | 0 => t.v0 | 1 => t.v1 | .succ (.succ _) => t.v2

/-- Coordinate `k` of a sum of terms. -/
def evT (x w : V5 Int) (d : Deg) (k : Nat) : List Term → Int
  | [] => 0
  | t :: l => Int.add (Int.mul (t.v k) (hom x w d t.e)) (evT x w d k l)

def evS (x w : V5 Int) (d : Deg) : List STerm → Int
  | [] => 0
  | t :: l => Int.add (Int.mul t.c (hom x w d t.e)) (evS x w d l)

/-- The vertices. -/
def vx (j : Nat) : Int := match j with | 0 => -7 | 1 => 7 | 2 => 7 | 3 => 3 | 4 => -4 | 5 => -4 | _ => 7
def vy (j : Nat) : Int := match j with | 0 => 7 | 1 => -7 | 2 => 7 | 3 => -4 | 4 => 3 | 5 => -4 | _ => 7
def vz (j : Nat) : Int := match j with | 0 => 7 | 1 => 7 | 2 => -7 | 3 => -4 | 4 => -4 | 5 => 3 | _ => 7

def dot (a0 a1 a2 b0 b1 b2 : Int) : Int := Int.add (Int.add (Int.mul a0 b0) (Int.mul a1 b1)) (Int.mul a2 b2)
/-- A coordinate of a cross product. -/
def crs (a1 a2 b1 b2 : Int) : Int := Int.sub (Int.mul a1 b2) (Int.mul a2 b1)

/-! ## The test of the digits -/

/-- `m` digits `1` in the base `2 ^ b`, times `2 ^ (b - 1)`. -/
def mask (b m : Nat) : Nat :=
  Nat.mul (Nat.pow 2 (Nat.sub b 1)) (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul b m)) 1) (Nat.sub (Nat.pow 2 b) 1))

/-- No digit of `N` is negative. -/
def pos (T : Nat) (N : Int) : Bool :=
  match Int.add N (Int.ofNat T) with
  | .ofNat m => Nat.beq (Nat.land m T) T
  | .negSucc _ => false

/-- The places of the digits for the degree `d`: `1`, `s1`, … -/
def Deg.s1 (d : Deg) : Nat := Nat.succ d.x0
def Deg.s2 (d : Deg) : Nat := Nat.mul d.s1 (Nat.succ d.x1)
def Deg.s3 (d : Deg) : Nat := Nat.mul d.s2 (Nat.succ d.x2)
def Deg.s4 (d : Deg) : Nat := Nat.mul d.s3 (Nat.succ d.x3)
/-- The number of digits for the degree `d`. -/
def Deg.size (d : Deg) : Nat := Nat.mul d.s4 (Nat.succ d.x4)

/-- The values of `y`: the digits for the degree `d` are at different places. -/
def ys (b : Nat) (d : Deg) : V5 Int :=
  ⟨Int.ofNat (Nat.pow 2 b), Int.ofNat (Nat.pow 2 (Nat.mul b d.s1)), Int.ofNat (Nat.pow 2 (Nat.mul b d.s2)), Int.ofNat (Nat.pow 2 (Nat.mul b d.s3)),
   Int.ofNat (Nat.pow 2 (Nat.mul b d.s4))⟩

/-- `lo + hi y`. -/
def pts (lo hi y : V5 Int) : V5 Int :=
  ⟨Int.add lo.x0 (Int.mul hi.x0 y.x0), Int.add lo.x1 (Int.mul hi.x1 y.x1), Int.add lo.x2 (Int.mul hi.x2 y.x2),
   Int.add lo.x3 (Int.mul hi.x3 y.x3), Int.add lo.x4 (Int.mul hi.x4 y.x4)⟩

/-- `den (1 + y)`. -/
def wts (den : V5 Nat) (y : V5 Int) : V5 Int :=
  ⟨Int.mul (Int.ofNat den.x0) (Int.add 1 y.x0), Int.mul (Int.ofNat den.x1) (Int.add 1 y.x1), Int.mul (Int.ofNat den.x2) (Int.add 1 y.x2),
   Int.mul (Int.ofNat den.x3) (Int.add 1 y.x3), Int.mul (Int.ofNat den.x4) (Int.add 1 y.x4)⟩

/-- The product of the powers `w ^ d`. -/
def wt (x w : V5 Int) (d : Deg) : Int := hom x w d ⟨0, 0, 0, 0, 0⟩

/-! ## The inequality -/

/-- A coordinate of `N v_i × n - R`, where `Y` belongs to `N e_l × n`. -/
def side (i : Nat) (Y0 Y1 Y2 R : Int) : Int := Int.sub (dot (vx i) (vy i) (vz i) Y0 Y1 Y2) R

/-- `c · ((N v_i - D v_j) × n)`, where `Y l` is `N e_l × n` and `m` is `D n`. -/
def cval (Y00 Y01 Y02 Y10 Y11 Y12 Y20 Y21 Y22 m0 m1 m2 : Int) (t : Contact) : Int :=
  dot t.c0 t.c1 t.c2 (side t.i Y00 Y10 Y20 (crs (vy t.j) (vz t.j) m1 m2)) (side t.i Y01 Y11 Y21 (crs (vz t.j) (vx t.j) m2 m0))
    (side t.i Y02 Y12 Y22 (crs (vx t.j) (vy t.j) m0 m1))

def csum (f : Contact → Int) : List Contact → Int
  | [] => 0
  | t :: l => Int.add (f t) (csum f l)

/-- The sum over the powers of `s`. -/
def psum (f : Contact → Int) (S : Nat → Int) : Nat → List (List Contact) → Int
  | _, [] => 0
  | e, l :: L => Int.add (Int.mul (S e) (csum f l)) (psum f S (Nat.succ e) L)

/-- The sum over the contacts, from the columns `N e_l` of the rotation. -/
def val2 (n0 n1 n2 N00 N10 N20 N01 N11 N21 N02 N12 N22 D : Int) (S : Nat → Int) (L : List (List Contact)) : Int :=
  psum (cval (crs N10 N20 n1 n2) (crs N20 N00 n2 n0) (crs N00 N10 n0 n1) (crs N11 N21 n1 n2) (crs N21 N01 n2 n0) (crs N01 N11 n0 n1)
    (crs N12 N22 n1 n2) (crs N22 N02 n2 n0) (crs N02 N12 n0 n1) (Int.mul D n0) (Int.mul D n1) (Int.mul D n2)) S 0 L

/-- The rotation from the products of the quaternion's components. -/
def val1 (n0 n1 n2 qq u00 u11 u22 u01 u02 u12 q0 q1 q2 : Int) (S : Nat → Int) (L : List (List Contact)) : Int :=
  val2 n0 n1 n2
    (Int.sub (Int.add qq u00) (Int.add u11 u22)) (Int.mul 2 (Int.add u01 q2)) (Int.mul 2 (Int.sub u02 q1))
    (Int.mul 2 (Int.sub u01 q2)) (Int.sub (Int.add qq u11) (Int.add u00 u22)) (Int.mul 2 (Int.add u12 q0))
    (Int.mul 2 (Int.add u02 q1)) (Int.mul 2 (Int.sub u12 q0)) (Int.sub (Int.add qq u22) (Int.add u00 u11))
    (Int.add (Int.add qq u00) (Int.add u11 u22)) S L

/-- The left side of the inequality, for the view `n` and the quaternion `Q + u`. -/
def val (n0 n1 n2 Q u0 u1 u2 : Int) (S : Nat → Int) (L : List (List Contact)) : Int :=
  val1 n0 n1 n2 (Int.mul Q Q) (Int.mul u0 u0) (Int.mul u1 u1) (Int.mul u2 u2) (Int.mul u0 u1) (Int.mul u0 u2) (Int.mul u1 u2)
    (Int.mul Q u0) (Int.mul Q u1) (Int.mul Q u2) S L

/-- `2 a² + b² - z (2 c + z)`. -/
def gc1 (a b c z : Int) : Int :=
  Int.sub (Int.add (Int.mul 2 (Int.mul a a)) (Int.mul b b)) (Int.mul z (Int.add (Int.mul 2 c) z))
/-- The condition of the cell: `2 Q² |n|² - (Q (n·m) + u·(m × n))²` for `m = (1, 0, -1)`. -/
def gc (n0 n1 n2 Q u0 u1 u2 : Int) : Int :=
  gc1 (Int.mul Q n1) (Int.mul Q (Int.add n0 n2)) (Int.mul Q (Int.sub n0 n2)) (Int.sub (Int.mul n1 (Int.add u0 u2)) (Int.mul u1 (Int.add n0 n2)))

/-! ## The supports -/

/-- `∑ z ^ k f k`, for the vertices `k`. -/
def sumz (f : Nat → Int) (z : Int) : Int :=
  Int.add (f 0) (Int.mul z (Int.add (f 1) (Int.mul z (Int.add (f 2) (Int.mul z (Int.add (f 3) (Int.mul z (Int.add (f 4) (Int.mul z
    (Int.add (f 5) (Int.mul z (f 6))))))))))))
/-- `∑ z ^ k (v_j - v_k)`: a coordinate. -/
def dif (f : Nat → Int) (z : Int) (j : Nat) : Int := Int.sub (Int.mul (f j) (sumz (fun _ => 1) z)) (sumz f z)

/-- `n · (c × w)`. -/
def tri (n0 n1 n2 c0 c1 c2 w0 w1 w2 : Int) : Int := dot n0 n1 n2 (crs c1 c2 w1 w2) (crs c2 c0 w2 w0) (crs c0 c1 w0 w1)

def small (cb : Nat) (c : Int) : Bool := Nat.ble (Int.natAbs c) (Nat.pow 2 cb)

/-- The conditions for one contact: its size, and the support. -/
def sup (T cb : Nat) (n0 n1 n2 z : Int) (t : Contact) : Bool :=
  small cb t.c0 && (small cb t.c1 && (small cb t.c2 &&
    pos T (tri n0 n1 n2 t.c0 t.c1 t.c2 (dif vx z t.j) (dif vy z t.j) (dif vz z t.j))))

def isZ (x : Int) : Bool := match x with | .ofNat n => Nat.beq n 0 | .negSucc _ => false

/-- The sum of the vectors and of `(a, b, c)` is 0. -/
def bal (a b c : Int) : List Contact → Bool
  | [] => isZ a && (isZ b && isZ c)
  | t :: l => bal (Int.add a t.c0) (Int.add b t.c1) (Int.add c t.c2) l

def allC (p : Contact → Bool) : List Contact → Bool
  | [] => true
  | t :: l => p t && allC p l

def allL (p : List Contact → Bool) : List (List Contact) → Bool
  | [] => true
  | l :: L => p l && allL p L

/-- One of the vectors is not parallel to `c`. -/
def npar (c0 c1 c2 : Int) : List Contact → Bool
  | [] => false
  | t :: l => !(isZ (crs c1 c2 t.c1 t.c2) && (isZ (crs c2 c0 t.c2 t.c0) && isZ (crs c0 c1 t.c0 t.c1))) || npar c0 c1 c2 l

/-- Two of the vectors for the same power of `s` are not parallel. -/
def nontriv : List (List Contact) → Bool
  | [] => false
  | l :: L => (match l with | [] => false | t :: l => npar t.c0 t.c1 t.c2 l) || nontriv L

/-- `2 ^ 10 x ≥ w`, digit by digit. -/
def big (T : Nat) (w x : Int) : Bool := pos T (Int.sub (Int.mul 1024 x) w)

/-- A coordinate of `n × c` has the same sign in the whole box, for the first vector `c`. (`w` is the product of the weights for the degree of `n`.) -/
def cross1 (T : Nat) (n0 n1 n2 w : Int) : List (List Contact) → Bool
  | [] => false
  | l :: L => match l with
    | [] => cross1 T n0 n1 n2 w L
    | t :: _ => (big T w (crs n1 n2 t.c1 t.c2) || big T w (Int.neg (crs n1 n2 t.c1 t.c2))) ||
        ((big T w (crs n2 n0 t.c2 t.c0) || big T w (Int.neg (crs n2 n0 t.c2 t.c0))) ||
          (big T w (crs n0 n1 t.c0 t.c1) || big T w (Int.neg (crs n0 n1 t.c0 t.c1))))

/-! ## Nodes -/

/-- The degree of the sum over the contacts. -/
def Chart.df (C : Chart) : Deg := ((C.du.add C.du).add C.dn).add (Deg.s C.E)
/-- The degree of the condition for the cell. -/
def Chart.dg (C : Chart) : Deg := (C.du.add C.dn).add (C.du.add C.dn)
def Chart.dgr (C : Chart) : Deg := C.dg.add (Deg.r C.r)
/-- The degree of the supports: the digits for the outer vertices are at the place of the fourth variable. -/
def Chart.ds (C : Chart) : Deg := ⟨C.dn.x0, C.dn.x1, C.dn.x2, 6, 0⟩

/-- `F` applied to the coordinates of the view and of the quaternion. -/
def withPose {α : Type} (C : Chart) (x w : V5 Int) (F : (n0 n1 n2 Q u0 u1 u2 : Int) → α) : α :=
  F (evT x w C.dn 0 C.n) (evT x w C.dn 1 C.n) (evT x w C.dn 2 C.n) (Int.mul (Int.ofNat C.q) (wt x w C.du)) (evT x w C.du 0 C.u) (evT x w C.du 1 C.u)
    (evT x w C.du 2 C.u)

/-- The multipliers. -/
def gpart (C : Chart) (x w : V5 Int) (l0 l1 : Nat) (g : Int) : Int :=
  Int.add (Int.mul (Int.ofNat l0) (Int.mul (wt x w (C.d.sub C.dg)) g))
    (Int.mul (Int.ofNat l1) (Int.mul (Int.mul (wt x w (C.d.sub C.dgr)) (hom x w (Deg.r C.r) (Deg.r C.r))) g))

/-- The multipliers, if the chart has any. -/
def gopt (C : Chart) (x w : V5 Int) (l0 l1 : Nat) : Int :=
  match C.mir with
  | false => 0
  | true => gpart C x w l0 l1 (withPose C x w gc)

/-- The left side minus the multipliers. -/
def ineqN (C : Chart) (l0 l1 : Nat) (L : List (List Contact)) (x w : V5 Int) : Int :=
  Int.sub (Int.mul (wt x w (C.d.sub C.df)) (withPose C x w (fun n0 n1 n2 Q u0 u1 u2 => val n0 n1 n2 Q u0 u1 u2 (fun e => hom x w (Deg.s C.E) (Deg.s e)) L)))
    (gopt C x w l0 l1)

def supports (C : Chart) (cb : Nat) (L : List (List Contact)) (x w : V5 Int) : Bool :=
  allL (allC (sup (mask (Nat.add C.bs cb) C.ds.size) cb (evT x w C.dn 0 C.n) (evT x w C.dn 1 C.n) (evT x w C.dn 2 C.n) (ys (Nat.add C.bs cb) C.ds).x3)) L

/-- One of the directions `n × c` is not 0. -/
def nonzero (C : Chart) (cb : Nat) (L : List (List Contact)) (x w : V5 Int) : Bool :=
  nontriv L || cross1 (mask (Nat.add C.bs cb) C.ds.size) (evT x w C.dn 0 C.n) (evT x w C.dn 1 C.n) (evT x w C.dn 2 C.n) (wt x w C.dn) L

/-- At most `2 ^ 6` contacts for each power, and `E + 1` powers. -/
def count (E : Nat) (L : List (List Contact)) : Bool := Nat.ble L.length (Nat.succ E) && allL (fun l => Nat.ble l.length 64) L

def leafOk (C : Chart) (cb l0 l1 : Nat) (L : List (List Contact)) (lo hi : V5 Int) : Bool :=
  count C.E L && (allL (bal 0 0 0) L && (nonzero C cb L (pts lo hi (ys (Nat.add C.bs cb) C.ds)) (wts C.den (ys (Nat.add C.bs cb) C.ds)) && ((Nat.ble l0 (Nat.pow 2 cb) && Nat.ble l1 (Nat.pow 2 cb)) &&
    (supports C cb L (pts lo hi (ys (Nat.add C.bs cb) C.ds)) (wts C.den (ys (Nat.add C.bs cb) C.ds)) &&
      pos (mask (Nat.add C.b cb) C.d.size) (ineqN C l0 l1 L (pts lo hi (ys (Nat.add C.b cb) C.d)) (wts C.den (ys (Nat.add C.b cb) C.d)))))))

/-! ## Bounds, and the conditions for a chart -/

/-- The sum of the absolute values. -/
def sumT : List Term → Nat
  | [] => 0
  | t :: l => Nat.add (Nat.add t.v0.natAbs (Nat.add t.v1.natAbs t.v2.natAbs)) (sumT l)
def sumS : List STerm → Nat
  | [] => 0
  | t :: l => Nat.add t.c.natAbs (sumS l)

/-- The bound `∏ (2 B_i) ^ d_i` for the box. -/
def mu (B : V5 Nat) (d : Deg) : Nat :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.pow (Nat.mul 2 B.x0) d.x0) (Nat.pow (Nat.mul 2 B.x1) d.x1)) (Nat.pow (Nat.mul 2 B.x2) d.x2))
    (Nat.pow (Nat.mul 2 B.x3) d.x3)) (Nat.pow (Nat.mul 2 B.x4) d.x4)

/-- With `N`, `U` the sums for the view and the rotation: the bound for the inequality, if the numbers in the leaf are at most 1. -/
def Kb (E q N U : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.add q U) (Nat.add q U)) (Nat.add (Nat.mul (Nat.mul 43008 (Nat.succ E)) N) (Nat.mul 32 (Nat.mul N N)))
/-- The bound for the supports. -/
def Ks (N : Nat) : Nat := Nat.add (Nat.mul 2048 N) 1

/-- The number of binary digits for numbers up to `x`, with sign. -/
def width (x : Nat) : Nat := Nat.add (Nat.log2 x) 2

def allT (p : Term → Bool) : List Term → Bool
  | [] => true
  | t :: l => p t && allT p l
def allS (p : STerm → Bool) : List STerm → Bool
  | [] => true
  | t :: l => p t && allS p l
def allCh (p : List STerm → Bool) : List (List STerm) → Bool
  | [] => true
  | l :: L => p l && allCh p L

def isZero (n : Nat) : Bool := Nat.beq n 0

/-- The degrees, the denominators and the numbers of digits are correct. -/
def Chart.good (C : Chart) : Bool :=
  (allT (fun t => t.e.le C.dn) C.n && allT (fun t => t.e.le C.du) C.u) &&
  ((isZero C.dn.x3 && isZero C.dn.x4) &&
  ((C.df.le C.d && (!C.mir || (C.dg.le C.d && C.dgr.le C.d))) &&
  ((Nat.blt (Nat.mul (Kb C.E C.q (sumT C.n) (sumT C.u)) (mu C.B C.d)) (Nat.pow 2 (Nat.sub C.b 1)) &&
    Nat.blt (Nat.mul (Ks (sumT C.n)) (mu C.B C.dn)) (Nat.pow 2 (Nat.sub C.bs 1))) &&
  (allCh (fun l => allS (fun t => t.e.le C.dc) l && Nat.blt (Nat.mul (sumS l) (mu C.B C.dc)) (Nat.pow 2 (Nat.sub C.bc 1))) C.cham &&
  ((Nat.blt 0 C.den.x0 && (Nat.blt 0 C.den.x1 && (Nat.blt 0 C.den.x2 && (Nat.blt 0 C.den.x3 && Nat.blt 0 C.den.x4)))) &&
  ((Nat.blt 0 C.b && (Nat.blt 0 C.bs && Nat.blt 0 C.bc)) && Deg.le C.den C.B))))))

/-- `|v i| ≤ B i`. -/
def inB (B : V5 Nat) (v : V5 Int) : Bool :=
  Nat.ble v.x0.natAbs B.x0 && (Nat.ble v.x1.natAbs B.x1 && (Nat.ble v.x2.natAbs B.x2 && (Nat.ble v.x3.natAbs B.x3 && Nat.ble v.x4.natAbs B.x4)))

/-- `v` at the place `i`. -/
def V5.at {α : Type} (v : V5 α) (i : Nat) : α := match i with | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3 | _ => v.x4
def V5.put {α : Type} (v : V5 α) (i : Nat) (a : α) : V5 α :=
  match i with
  | 0 => ⟨a, v.x1, v.x2, v.x3, v.x4⟩ | 1 => ⟨v.x0, a, v.x2, v.x3, v.x4⟩ | 2 => ⟨v.x0, v.x1, a, v.x3, v.x4⟩
  | 3 => ⟨v.x0, v.x1, v.x2, a, v.x4⟩ | _ => ⟨v.x0, v.x1, v.x2, v.x3, a⟩

def intLt (x y : Int) : Bool := match Int.sub y x with | .ofNat n => Nat.blt 0 n | .negSucc _ => false

/-- The monomial is one variable. -/
def Deg.one (e : Deg) : Bool := Nat.beq (Nat.add e.x0 (Nat.add e.x1 (Nat.add e.x2 (Nat.add e.x3 e.x4)))) 1

/-- `x_i` is in the sum only in terms `c x_i` with `c > 0`; and there is such a term, or `b`. -/
def linIn (i : Nat) : Bool → List STerm → Bool
  | b, [] => b
  | b, t :: l => match V5.at t.e i with
    | 0 => linIn i b l
    | .succ _ => t.e.one && (intLt 0 t.c && linIn i true l)

def nth : Nat → List (List STerm) → List STerm
  | _, [] => []
  | 0, l :: _ => l
  | .succ k, _ :: L => nth k L

/-- The inequality `l ≥ 0` is false in the box. If `strict`, the upper end of the range of `x_i` belongs to the next box. -/
def outOk (C : Chart) (l : List STerm) (i : Nat) (strict : Bool) (x w : V5 Int) : Bool :=
  strict && (linIn i false l && pos (mask C.bc C.dc.size) (Int.neg (evS x w C.dc l)))

/-- The middle. -/
def mid (x y : Int) : Int := Int.ediv (Int.add x y) 2

/-- The test for a tree. `R` are the upper ends of the first box. -/
def run (C : Chart) (R : V5 Int) : Tree → V5 Int → V5 Int → Bool
  | .split i l r, lo, hi => run C R l lo (hi.put i (mid (lo.at i) (hi.at i))) && run C R r (lo.put i (mid (lo.at i) (hi.at i))) hi
  | .leaf cb l0 l1 c, lo, hi => leafOk C cb l0 l1 c lo hi
  | .out k i, lo, hi => outOk C (nth k C.cham) i (intLt (hi.at i) (R.at i)) (pts lo hi (ys C.bc C.dc)) (wts C.den (ys C.bc C.dc))

/-- The complete test for a chart, with the root box and the tree. -/
def test (C : Chart) (lo hi : V5 Int) (T : Tree) : Bool := C.good && ((inB C.B lo && inB C.B hi) && run C hi T lo hi)

/-- The chart is correct on the root box. -/
def Ok (C : Chart) (lo hi : V5 Int) : Prop := ∃ T, test C lo hi T = true

end CompactSeptopert.Local

end
