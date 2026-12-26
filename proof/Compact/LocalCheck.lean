module

public import Compact.Solid
public import Compact.PolyEval

@[expose] public section

/-!
# Local charts: the checker

This file has only definitions. `LocalTree.lean` proves that the test is correct.

**Charts.** A chart gives a view `n(x)` and a quaternion `q + u(x)`, for `x = (s, x₁, x₂, a, b)`. Here `n` and `u` are lists of terms, each a
monomial in `x` times an integer vector, and `q` is a natural number.

**Boxes.** Coordinate `i` of `x` is in `[lo i, hi i] / den i`; `den i` is fixed in a chart.

**Leaves.** For each power `e = 0, 1, 2, …` of `s` there is a list of contacts: inner vertex `i`, outer vertex `j`, vector `c`. The vectors of each list have
the sum 0. The conditions are polynomial inequalities on the box:

* the support of the direction `n × c` is at the vertex `j`;
* `∑ s ^ e c · ((N v_i - D v_j) × n) ≥ l₀ g + l₁ r g + |u|²`, where `N / D` is the rotation, `g ≥ 0` is the condition of the cell for a mirror, and `r` is a
  power of `x₂`. For a fit, also with contact, the left side is at most 0, and so `u = 0`.

The inequalities are tested as in `PolyEval.lean`.
-/

namespace Compact.Local

/-- The vector `c` at the inner vertex `i` and the outer vertex `j`. -/
structure Contact where
  (i j : Nat)
  (c0 c1 c2 : Int)

/-- A chart: a view and a quaternion that are polynomials in `x = (s, x₁, x₂, a, b)`. -/
structure Chart where
  P : Solid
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
  /-- The normal of the mirror whose condition is used, if there is one. -/
  mir : Option Pt

/-- The certificate for a chart. -/
inductive Tree where
  /-- Split the box in the middle of variable `i`. -/
  | split (i : Nat) (l r : Tree)
  /-- A leaf: the size `cb` of its numbers, the multipliers, and the contacts for each power of `s`. -/
  | leaf (cb l0 l1 : Nat) (c : List (List Contact))
  /-- The views are not in the chamber: the inequality `k` is false. It is strict because of variable `i`. -/
  | out (k i : Nat)

/-! ## The inequality -/

section
variable (P : Solid)

/-- The coordinates of the vertices. -/
def vx (j : Nat) : Int := (pick P.pts j).1
def vy (j : Nat) : Int := (pick P.pts j).2.1
def vz (j : Nat) : Int := (pick P.pts j).2.2

/-- A coordinate of `N v_i × n - R`, where `Y` belongs to `N e_l × n`. -/
def side (i : Nat) (Y0 Y1 Y2 R : Int) : Int := Int.sub (dot (vx P i) (vy P i) (vz P i) Y0 Y1 Y2) R

/-- `c · ((N v_i - D v_j) × n)`, where `Y l` is `N e_l × n` and `m` is `D n`. -/
def cval (Y00 Y01 Y02 Y10 Y11 Y12 Y20 Y21 Y22 m0 m1 m2 : Int) (t : Contact) : Int :=
  dot t.c0 t.c1 t.c2 (side P t.i Y00 Y10 Y20 (crs (vy P t.j) (vz P t.j) m1 m2)) (side P t.i Y01 Y11 Y21 (crs (vz P t.j) (vx P t.j) m2 m0))
    (side P t.i Y02 Y12 Y22 (crs (vx P t.j) (vy P t.j) m0 m1))

/-- The sum over a list of contacts. -/
def csum (f : Contact → Int) : List Contact → Int
  | [] => 0
  | t :: l => Int.add (f t) (csum f l)

/-- The sum over the powers of `s`. -/
def psum (f : Contact → Int) (S : Nat → Int) : Nat → List (List Contact) → Int
  | _, [] => 0
  | e, l :: L => Int.add (Int.mul (S e) (csum f l)) (psum f S (Nat.succ e) L)

/-- The sum over the contacts, from the columns `N e_l` of the rotation. -/
def val2 (n0 n1 n2 N00 N10 N20 N01 N11 N21 N02 N12 N22 D : Int) (S : Nat → Int) (L : List (List Contact)) : Int :=
  psum (cval P (crs N10 N20 n1 n2) (crs N20 N00 n2 n0) (crs N00 N10 n0 n1) (crs N11 N21 n1 n2) (crs N21 N01 n2 n0) (crs N01 N11 n0 n1)
    (crs N12 N22 n1 n2) (crs N22 N02 n2 n0) (crs N02 N12 n0 n1) (Int.mul D n0) (Int.mul D n1) (Int.mul D n2)) S 0 L

/-- The rotation from the products of the quaternion's components. -/
def val1 (n0 n1 n2 qq u00 u11 u22 u01 u02 u12 q0 q1 q2 : Int) (S : Nat → Int) (L : List (List Contact)) : Int :=
  val2 P n0 n1 n2
    (Int.sub (Int.add qq u00) (Int.add u11 u22)) (Int.mul 2 (Int.add u01 q2)) (Int.mul 2 (Int.sub u02 q1))
    (Int.mul 2 (Int.sub u01 q2)) (Int.sub (Int.add qq u11) (Int.add u00 u22)) (Int.mul 2 (Int.add u12 q0))
    (Int.mul 2 (Int.add u02 q1)) (Int.mul 2 (Int.sub u12 q0)) (Int.sub (Int.add qq u22) (Int.add u00 u11))
    (Int.add (Int.add qq u00) (Int.add u11 u22)) S L

/-- The left side of the inequality, for the view `n` and the quaternion `Q + u`. -/
def val (n0 n1 n2 Q u0 u1 u2 : Int) (S : Nat → Int) (L : List (List Contact)) : Int :=
  val1 P n0 n1 n2 (Int.mul Q Q) (Int.mul u0 u0) (Int.mul u1 u1) (Int.mul u2 u2) (Int.mul u0 u1) (Int.mul u0 u2) (Int.mul u1 u2)
    (Int.mul Q u0) (Int.mul Q u1) (Int.mul Q u2) S L

end

/-- The last step of `gc`. -/
def gc1 (mm Q nn z : Int) : Int := Int.sub (Int.mul mm (Int.mul (Int.mul Q Q) nn)) (Int.mul z z)
/-- The condition of the cell for the mirror with the normal `m`: `|m|² Q² |n|² - (Q (n · m) + u · (m × n))²`. -/
def gc (m : Pt) (n0 n1 n2 Q u0 u1 u2 : Int) : Int :=
  gc1 (dot m.1 m.2.1 m.2.2 m.1 m.2.1 m.2.2) Q (dot n0 n1 n2 n0 n1 n2)
    (Int.add (Int.mul Q (dot m.1 m.2.1 m.2.2 n0 n1 n2)) (dot u0 u1 u2 (crs m.2.1 m.2.2 n1 n2) (crs m.2.2 m.1 n2 n0) (crs m.1 m.2.1 n0 n1)))

/-! ## The supports -/

/-- `∑ z ^ k f v_k`, for the vertices `v_k`. -/
def sumz (f : Pt → Int) (z : Int) : List Pt → Int
  | [] => 0
  | v :: l => Int.add (f v) (Int.mul z (sumz f z l))
/-- `∑ z ^ k (v_j - v_k)`: the coordinate `f`. -/
def dif (P : Solid) (f : Pt → Int) (z : Int) (j : Nat) : Int := Int.sub (Int.mul (f (pick P.pts j)) (sumz (fun _ => 1) z P.pts)) (sumz f z P.pts)

/-- `n · (c × w)`. -/
def tri (n0 n1 n2 c0 c1 c2 w0 w1 w2 : Int) : Int := dot n0 n1 n2 (crs c1 c2 w1 w2) (crs c2 c0 w2 w0) (crs c0 c1 w0 w1)

/-- `|c| ≤ 2 ^ cb`. -/
def small (cb : Nat) (c : Int) : Bool := Nat.ble (Int.natAbs c) (Nat.pow 2 cb)

/-- The conditions for one contact: its size, and the support. -/
def sup (P : Solid) (T cb : Nat) (n0 n1 n2 z : Int) (t : Contact) : Bool :=
  small cb t.c0 && (small cb t.c1 && (small cb t.c2 &&
    pos T (tri n0 n1 n2 t.c0 t.c1 t.c2 (dif P (·.1) z t.j) (dif P (·.2.1) z t.j) (dif P (·.2.2) z t.j))))

/-- `x = 0`. -/
def isZ (x : Int) : Bool := match x with | .ofNat n => Nat.beq n 0 | .negSucc _ => false

/-- The sum of the vectors and of `(a, b, c)` is 0. -/
def bal (a b c : Int) : List Contact → Bool
  | [] => isZ a && (isZ b && isZ c)
  | t :: l => bal (Int.add a t.c0) (Int.add b t.c1) (Int.add c t.c2) l

/-- The test `p` for all contacts of a list, and of all lists. -/
def allC (p : Contact → Bool) : List Contact → Bool
  | [] => true
  | t :: l => p t && allC p l

def allL (p : List Contact → Bool) : List (List Contact) → Bool
  | [] => true
  | l :: L => p l && allL p L

/-! ## Nodes -/

/-- The degree of the sum over the contacts. -/
def Chart.df (C : Chart) : Deg := ((C.du.add C.du).add C.dn).add (Deg.s C.E)
/-- The degree of the condition for the cell. -/
def Chart.dg (C : Chart) : Deg := (C.du.add C.dn).add (C.du.add C.dn)
/-- The degree of the condition, times the power of `x₂` in its second multiplier. -/
def Chart.dgr (C : Chart) : Deg := C.dg.add (Deg.r C.r)
/-- The degree of the supports: the digits for the outer vertices are at the place of the fourth variable. -/
def Chart.ds (C : Chart) : Deg := ⟨C.dn.x0, C.dn.x1, C.dn.x2, Nat.sub C.P.pts.length 1, 0⟩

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
  | none => 0
  | some m => gpart C x w l0 l1 (withPose C x w (gc m))

/-- The left side minus `|u|²` and the multipliers. -/
def ineqN (C : Chart) (l0 l1 : Nat) (L : List (List Contact)) (x w : V5 Int) : Int :=
  Int.sub (Int.mul (wt x w (C.d.sub C.df)) (withPose C x w (fun n0 n1 n2 Q u0 u1 u2 =>
      Int.sub (val C.P n0 n1 n2 Q u0 u1 u2 (fun e => hom x w (Deg.s C.E) (Deg.s e)) L) (Int.mul (wt x w (C.dn.add (Deg.s C.E))) (dot u0 u1 u2 u0 u1 u2)))))
    (gopt C x w l0 l1)

/-- The conditions for all contacts. -/
def supports (C : Chart) (cb : Nat) (L : List (List Contact)) (x w : V5 Int) : Bool :=
  allL (allC (sup C.P (mask (Nat.add C.bs cb) C.ds.size) cb (evT x w C.dn 0 C.n) (evT x w C.dn 1 C.n) (evT x w C.dn 2 C.n) (ys (Nat.add C.bs cb) C.ds).x3)) L

/-- At most `2 ^ 6` contacts for each power, and `E + 1` powers. -/
def count (E : Nat) (L : List (List Contact)) : Bool := Nat.ble L.length (Nat.succ E) && allL (fun l => Nat.ble l.length 64) L

/-- The test for a leaf. -/
def leafOk (C : Chart) (cb l0 l1 : Nat) (L : List (List Contact)) (lo hi : V5 Int) : Bool :=
  count C.E L && (allL (bal 0 0 0) L && ((Nat.ble l0 (Nat.pow 2 cb) && Nat.ble l1 (Nat.pow 2 cb)) &&
    (supports C cb L (pts lo hi (ys (Nat.add C.bs cb) C.ds)) (wts C.den (ys (Nat.add C.bs cb) C.ds)) &&
      pos (mask (Nat.add C.b cb) C.d.size) (ineqN C l0 l1 L (pts lo hi (ys (Nat.add C.b cb) C.d)) (wts C.den (ys (Nat.add C.b cb) C.d))))))

/-! ## Bounds, and the conditions for a chart -/

/-- With `N`, `U` the sums for the view and the rotation: the bound for the inequality, if the numbers in the leaf are at most 1. -/
def Kb (P : Solid) (E q N U : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.add q U) (Nat.add q U)) (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 6144 P.m) (Nat.succ E)) N) (Nat.mul 72 (Nat.mul N N))) 3)
/-- The bound for the supports. -/
def Ks (P : Solid) (N : Nat) : Nat := Nat.mul (Nat.mul (Nat.mul 12 P.pts.length) P.m) N

/-- The test `p` for all inequalities of the chamber. -/
def allCh (p : List STerm → Bool) : List (List STerm) → Bool
  | [] => true
  | l :: L => p l && allCh p L

/-- `n = 0`. -/
def isZero (n : Nat) : Bool := Nat.beq n 0

/-- The normal of the mirror has the entries 0, 1 and -1, and the condition has a degree that is small enough. -/
def Chart.mirGood (C : Chart) : Bool :=
  match C.mir with
  | none => true
  | some m => (Nat.ble m.1.natAbs 1 && (Nat.ble m.2.1.natAbs 1 && Nat.ble m.2.2.natAbs 1)) && (C.dg.le C.d && C.dgr.le C.d)

/-- The degrees, the denominators and the numbers of digits are correct. -/
def Chart.good (C : Chart) : Bool :=
  (allT (fun t => t.e.le C.dn) C.n && allT (fun t => t.e.le C.du) C.u) &&
  ((isZero C.dn.x3 && isZero C.dn.x4) &&
  ((C.df.le C.d && C.mirGood) &&
  ((Nat.blt (Nat.mul (Kb C.P C.E C.q (sumT C.n) (sumT C.u)) (mu C.B C.d)) (Nat.pow 2 (Nat.sub C.b 1)) &&
    Nat.blt (Nat.mul (Ks C.P (sumT C.n)) (mu C.B C.dn)) (Nat.pow 2 (Nat.sub C.bs 1))) &&
  (allCh (fun l => allS (fun t => t.e.le C.dc) l && Nat.blt (Nat.mul (sumS l) (mu C.B C.dc)) (Nat.pow 2 (Nat.sub C.bc 1))) C.cham &&
  ((Nat.blt 0 C.den.x0 && (Nat.blt 0 C.den.x1 && (Nat.blt 0 C.den.x2 && (Nat.blt 0 C.den.x3 && Nat.blt 0 C.den.x4)))) &&
  ((Nat.blt 0 C.b && (Nat.blt 0 C.bs && Nat.blt 0 C.bc)) && Deg.le C.den C.B))))))

/-- `x < y`. -/
def intLt (x y : Int) : Bool := match Int.sub y x with | .ofNat n => Nat.blt 0 n | .negSucc _ => false

/-- The monomial is one variable. -/
def Deg.one (e : Deg) : Bool := Nat.beq (Nat.add e.x0 (Nat.add e.x1 (Nat.add e.x2 (Nat.add e.x3 e.x4)))) 1

/-- `x_i` is in the sum only in terms `c x_i` with `c > 0`; and there is such a term, or `b`. -/
def linIn (i : Nat) : Bool → List STerm → Bool
  | b, [] => b
  | b, t :: l => match V5.at t.e i with
    | 0 => linIn i b l
    | .succ _ => t.e.one && (intLt 0 t.c && linIn i true l)

/-- The inequality `k` of the chamber. If there is none, it is empty, and then `linIn` is false. -/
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

end Compact.Local

end
