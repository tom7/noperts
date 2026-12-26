module

public import Compact.LocalPack

@[expose] public section

/-!
# Charts with coefficients in a number field: the checker

This file has only definitions. `FieldTree.lean` proves that the test is correct.

Some solids have poses near the identity whose shadow touches the outer shadow for reasons that depend on the exact coordinates of the vertices. There no integer solid that is close to the
true solid helps, and the inequalities have no room. So the charts of this file have coefficients in the field of the vertices, and the test is exact. The conclusion is weaker
than the one of `Local.Chart`, which is for integer solids: **no pose of the chart is a passage**. A fit with contact is possible.

**Numbers.** `ℤ[θ]` has the elements `a + b θ + c θ²`, where `θ³ = r₀ + r₁ θ + r₂ θ²`. For `θ` of degree 2 there is such an equation too. The integers `a`, `b`, `c` are values of
polynomials at large integers, as in `PolyEval.lean`; a `Num` has them and a bound `m`, so the checker computes the bounds for the digits itself. An element is not negative if
`w₀ a + w₁ b + w₂ c ≥ 0` for some vectors `w`, the corners, which have `(1, θ, θ²)` between them.

**Leaves.** The contacts are as in `LocalCheck.lean`, but a vector is `c₀ b₀ + c₁ b₁ + c₂ b₂` for a basis in the field. With `h = n × c`, the conditions on the box are

* `h · (v_j - v_k) ≥ 0` for all vertices `v_k`;
* `∑ s ^ e h · (N v_i - D v_j) ≥ (l₀ + l₁ x ^ v) g`, with a monomial `x ^ v`, where `N / D` is the rotation and `g ≥ 0` is the condition of the cell for a mirror;
* for one of the contacts, `h · g ≥ (den s - lo) ^ p`. So the direction isn't 0, unless `s` is at the lower end of the box.

For a passage, the left side of the second inequality is negative.
-/

namespace Compact.Field

open Compact.Local

/-- The equation of `θ`, and the corners. -/
structure Fld where
  /-- `θ³ = r₀ + r₁ θ + r₂ θ²` -/
  (r0 r1 r2 : Int)
  /-- A bound for the coefficients of a product, if those of the factors are at most 1. -/
  k : Nat
  corners : List (Int × Int × Int)

/-! ### Numbers -/

/-- The number `a + b θ + c θ²`, with a bound for the coefficients. -/
structure Num where
  m : Nat
  (a b c : Int)

namespace Num
/-- The number 0. -/
def zero : Num := ⟨0, 0, 0, 0⟩
/-- The sum and the difference of two numbers. -/
def add (x y : Num) : Num := ⟨Nat.add x.m y.m, Int.add x.a y.a, Int.add x.b y.b, Int.add x.c y.c⟩
def sub (x y : Num) : Num := ⟨Nat.add x.m y.m, Int.sub x.a y.a, Int.sub x.b y.b, Int.sub x.c y.c⟩
/-- Multiply by an integer. -/
def smul (k : Int) (x : Num) : Num := ⟨Nat.mul k.natAbs x.m, Int.mul k x.a, Int.mul k x.b, Int.mul k x.c⟩
/-- Multiply by the value of a monomial. -/
def scale (h : Int) (x : Num) : Num := ⟨x.m, Int.mul h x.a, Int.mul h x.b, Int.mul h x.c⟩
/-- `p₀ + p₁ θ + p₂ θ² + p₃ θ³`, where `p₃` includes a part of the coefficient of `θ⁴`; the other part is `p₄ (r₀ θ + r₁ θ²)`. -/
def red (F : Fld) (m : Nat) (p0 p1 p2 p3 p4 : Int) : Num :=
  ⟨Nat.mul F.k m, Int.add p0 (Int.mul F.r0 p3), Int.add p1 (Int.add (Int.mul F.r1 p3) (Int.mul F.r0 p4)), Int.add p2 (Int.add (Int.mul F.r2 p3) (Int.mul F.r1 p4))⟩
/-- The product. -/
def mul (F : Fld) (x y : Num) : Num :=
  red F (Nat.mul x.m y.m) (Int.mul x.a y.a) (Int.add (Int.mul x.a y.b) (Int.mul x.b y.a)) (Int.add (Int.mul x.a y.c) (Int.add (Int.mul x.b y.b) (Int.mul x.c y.a)))
    (Int.add (Int.add (Int.mul x.b y.c) (Int.mul x.c y.b)) (Int.mul F.r2 (Int.mul x.c y.c))) (Int.mul x.c y.c)
end Num

/-- Three numbers. -/
structure Vec where
  (x y z : Num)

namespace Vec
/-- The vector 0. -/
def zero : Vec := ⟨Num.zero, Num.zero, Num.zero⟩
/-- The sum of two vectors. -/
def add (v w : Vec) : Vec := ⟨v.x.add w.x, v.y.add w.y, v.z.add w.z⟩
/-- An integer times a vector, and a number times a vector. -/
def smul (k : Int) (v : Vec) : Vec := ⟨v.x.smul k, v.y.smul k, v.z.smul k⟩
def mul (F : Fld) (a : Num) (v : Vec) : Vec := ⟨a.mul F v.x, a.mul F v.y, a.mul F v.z⟩
/-- The dot product and the cross product. -/
def dot (F : Fld) (v w : Vec) : Num := ((v.x.mul F w.x).add (v.y.mul F w.y)).add (v.z.mul F w.z)
def cross (F : Fld) (v w : Vec) : Vec :=
  ⟨(v.y.mul F w.z).sub (v.z.mul F w.y), (v.z.mul F w.x).sub (v.x.mul F w.z), (v.x.mul F w.y).sub (v.y.mul F w.x)⟩
/-- `c₀ v₀ + c₁ v₁ + c₂ v₂` -/
def lin (c0 c1 c2 : Int) (v0 v1 v2 : Vec) : Vec := ((v0.smul c0).add (v1.smul c1)).add (v2.smul c2)
end Vec

/-- An element of `ℤ[θ]`. -/
abbrev Elt := Int × Int × Int
/-- A point with coordinates in `ℤ[θ]`. -/
abbrev Pt := Elt × Elt × Elt

/-- The sum of the absolute values of the coefficients. -/
def Elt.size (x : Elt) : Nat := Nat.add x.1.natAbs (Nat.add x.2.1.natAbs x.2.2.natAbs)
/-- The element as a `Num`, where `m` is a bound. -/
def Elt.num (m : Nat) (x : Elt) : Num := ⟨m, x.1, x.2.1, x.2.2⟩
/-- A bound for the coefficients of the coordinates. -/
def Pt.size (v : Pt) : Nat := Nat.add (Elt.size v.1) (Nat.add (Elt.size v.2.1) (Elt.size v.2.2))
/-- The point as a `Vec`, where `m` is a bound. -/
def Pt.vec (m : Nat) (v : Pt) : Vec := ⟨Elt.num m v.1, Elt.num m v.2.1, Elt.num m v.2.2⟩
/-- The same with the bound `Pt.size`. -/
def Pt.vec' (v : Pt) : Vec := Pt.vec (Pt.size v) v

/-! ### Charts -/

/-- A monomial times a number. -/
structure FTerm where
  e : Deg
  a : Elt

/-- A chart: a view and a quaternion that are polynomials in `x = (s, x₁, x₂, a, b)`. -/
structure Chart where
  F : Fld
  /-- The vertices. -/
  vs : List Pt
  /-- A bound for the coefficients of the vertices. -/
  vm : Nat
  /-- The basis for the vectors of the contacts. -/
  (b0 b1 b2 : Pt)
  /-- The view. -/
  (n0 n1 n2 : List FTerm)
  /-- The quaternion. -/
  (q u0 u1 u2 : List FTerm)
  /-- The degrees of the view, of the quaternion, and of the polynomials in `regs`. -/
  (dn du dr : Deg)
  /-- The regions that are treated elsewhere: inequalities `p ≥ 0`. -/
  regs : List (List (List FTerm)) := []
  /-- The number of binary digits for the regions. -/
  br : Nat := 1
  /-- The denominators of the coordinates. -/
  den : V5 Nat
  /-- Bounds for the numerators and denominators. -/
  B : V5 Nat
  /-- The degree of the inequality. -/
  d : Deg
  /-- The largest power of `s` for a contact. -/
  E : Nat
  /-- The normal of the mirror whose condition is used, if there is one. -/
  mir : Option Pt := none
  /-- The monomial of the second multiplier. -/
  dv : Deg := ⟨0, 0, 0, 0, 0⟩

/-- The certificate for a chart. -/
inductive Tree where
  /-- Split the box in the middle of variable `i`. -/
  | split (i : Nat) (l r : Tree)
  /-- A leaf: the numbers of binary digits for the inequality and for the supports, the vector for the condition that a direction isn't 0, the multipliers, and the contacts for each
  power of `s`. -/
  | leaf (b bs : Nat) (g0 g1 g2 : Int) (l0 l1 : Nat) (c : List (List Contact))
  /-- The box is in the region `k`. -/
  | skip (k : Nat)

/-- The value of a polynomial, with degree `d`. -/
def evP (x w : V5 Int) (d : Deg) : List FTerm → Num
  | [] => Num.zero
  | t :: l => Num.add (Num.scale (hom x w d t.e) (Elt.num (Elt.size t.a) t.a)) (evP x w d l)

/-- No coefficient of the polynomial with the value `x` is negative; `T` is the mask for `b` digits, and `m` is the size of the box. -/
def nonneg (F : Fld) (b T m : Nat) (x : Num) : Bool := all F.corners
where
  /-- For each corner. -/
  all : List (Int × Int × Int) → Bool
    | [] => true
    | w :: l => (Nat.blt (Nat.mul (Nat.mul (Elt.size w) x.m) m) (Nat.pow 2 (Nat.sub b 1)) && pos T (Int.add (Int.add (Int.mul w.1 x.a) (Int.mul w.2.1 x.b)) (Int.mul w.2.2 x.c))) &&
      all l

/-! ### The inequality -/

section
variable (F : Fld)

/-- `h · (N v_i - D v_j)`, where `G l` belongs to `Nᵀ (n × b_l)` and `M l` to `D (n × b_l)`. -/
def cval (vs : List Pt) (vm : Nat) (G0 G1 G2 M0 M1 M2 : Vec) (t : Contact) : Num :=
  Num.sub (Vec.dot F (Vec.lin t.c0 t.c1 t.c2 G0 G1 G2) (Pt.vec vm (vs.getD t.i default))) (Vec.dot F (Vec.lin t.c0 t.c1 t.c2 M0 M1 M2) (Pt.vec vm (vs.getD t.j default)))

/-- The sum over a list of contacts. -/
def csum (f : Contact → Num) : List Contact → Num
  | [] => Num.zero
  | t :: l => Num.add (f t) (csum f l)

/-- The sum over the powers of `s`. -/
def psum (f : Contact → Num) (S : Nat → Int) : Nat → List (List Contact) → Num
  | _, [] => Num.zero
  | e, l :: L => Num.add (Num.scale (S e) (csum f l)) (psum f S (Nat.succ e) L)

/-- `Nᵀ v`, from the columns of `N`. -/
def tmul (N0 N1 N2 v : Vec) : Vec := ⟨Vec.dot F v N0, Vec.dot F v N1, Vec.dot F v N2⟩

/-- The sum over the contacts, from the columns of the rotation; `B l` is `n × b_l`. -/
def val2 (vs : List Pt) (vm : Nat) (B0 B1 B2 N0 N1 N2 : Vec) (D : Num) (S : Nat → Int) (L : List (List Contact)) : Num :=
  psum (cval F vs vm (tmul F N0 N1 N2 B0) (tmul F N0 N1 N2 B1) (tmul F N0 N1 N2 B2) (Vec.mul F D B0) (Vec.mul F D B1) (Vec.mul F D B2)) S 0 L

/-- The rotation from the products of the quaternion's components. -/
def val1 (vs : List Pt) (vm : Nat) (B0 B1 B2 : Vec) (qq u00 u11 u22 u01 u02 u12 q0 q1 q2 : Num) (S : Nat → Int) (L : List (List Contact)) : Num :=
  val2 F vs vm B0 B1 B2
    ⟨Num.sub (Num.add qq u00) (Num.add u11 u22), Num.smul 2 (Num.add u01 q2), Num.smul 2 (Num.sub u02 q1)⟩
    ⟨Num.smul 2 (Num.sub u01 q2), Num.sub (Num.add qq u11) (Num.add u00 u22), Num.smul 2 (Num.add u12 q0)⟩
    ⟨Num.smul 2 (Num.add u02 q1), Num.smul 2 (Num.sub u12 q0), Num.sub (Num.add qq u22) (Num.add u00 u11)⟩
    (Num.add (Num.add qq u00) (Num.add u11 u22)) S L

/-- The left side of the inequality, for the quaternion `Q + u`. -/
def val (vs : List Pt) (vm : Nat) (B0 B1 B2 : Vec) (Q : Num) (u : Vec) (S : Nat → Int) (L : List (List Contact)) : Num :=
  val1 F vs vm B0 B1 B2 (Q.mul F Q) (u.x.mul F u.x) (u.y.mul F u.y) (u.z.mul F u.z) (u.x.mul F u.y) (u.x.mul F u.z) (u.y.mul F u.z)
    (Q.mul F u.x) (Q.mul F u.y) (Q.mul F u.z) S L

/-- The condition of the cell for the mirror with the normal `m`: `|m|² Q² |n|² - (Q (n · m) + u · (m × n))²`. -/
def gc (m n : Vec) (Q : Num) (u : Vec) : Num :=
  Num.sub (((m.dot F m).mul F (Q.mul F Q)).mul F (n.dot F n)) (sq (Num.add (Q.mul F (n.dot F m)) (u.dot F (m.cross F n))))
where
  /-- The square. -/
  sq (x : Num) : Num := x.mul F x

end

/-! ### The supports -/

/-- `∑ z ^ k`. -/
def ones (z : Int) : List Pt → Int
  | [] => 0
  | _ :: l => Int.add 1 (Int.mul z (ones z l))
/-- `∑ z ^ k v_k`. -/
def sums (z : Int) : List Pt → Vec
  | [] => Vec.zero
  | v :: l => ⟨Num.add (Elt.num 0 v.1) (Num.scale z (sums z l).x), Num.add (Elt.num 0 v.2.1) (Num.scale z (sums z l).y), Num.add (Elt.num 0 v.2.2) (Num.scale z (sums z l).z)⟩

/-- `∑ z ^ k h · (v_j - v_k)`. The bound is for each `k`. -/
def dif (O : Int) (S h v : Vec) (F : Fld) : Num :=
  ⟨Nat.mul 2 (Vec.dot F h v).m, Int.sub (Int.mul O (Vec.dot F h v).a) (Vec.dot F h S).a, Int.sub (Int.mul O (Vec.dot F h v).b) (Vec.dot F h S).b,
   Int.sub (Int.mul O (Vec.dot F h v).c) (Vec.dot F h S).c⟩

/-- The first contact. -/
def first : List (List Contact) → Option Contact
  | [] => none
  | [] :: L => first L
  | (t :: _) :: _ => some t

/-! ### Nodes -/

namespace Chart
variable (C : Chart)

/-- The degree of the sum over the contacts. -/
def df : Deg := (C.dn.add (C.du.add C.du)).add (Deg.s C.E)
/-- The degree of the condition for the cell. -/
def dg : Deg := (C.du.add C.dn).add (C.du.add C.dn)
/-- The degree of the supports: the digits for the outer vertices are at the place of the fourth variable. -/
def ds : Deg := ⟨C.dn.x0, C.dn.x1, C.dn.x2, Nat.sub C.vs.length 1, 0⟩

/-- The view. -/
def nv (x w : V5 Int) : Vec := ⟨evP x w C.dn C.n0, evP x w C.dn C.n1, evP x w C.dn C.n2⟩
/-- The vector part and the scalar part of the quaternion. -/
def uv (x w : V5 Int) : Vec := ⟨evP x w C.du C.u0, evP x w C.du C.u1, evP x w C.du C.u2⟩
def qv (x w : V5 Int) : Num := evP x w C.du C.q
/-- The vectors `n × b`. -/
def nb (x w : V5 Int) (b : Pt) : Vec := Vec.cross C.F (C.nv x w) (Pt.vec' b)

/-- The multipliers. -/
def gpart (x w : V5 Int) (l0 l1 : Nat) (g : Num) : Num :=
  Num.scale (wt x w (C.d.sub (C.dv.add C.dg)))
    (Num.add (Num.smul (Int.ofNat l0) (Num.scale (wt x w C.dv) g)) (Num.smul (Int.ofNat l1) (Num.scale (hom x w C.dv C.dv) g)))

/-- Subtract the multipliers, if the chart has any. -/
def gopt (x w : V5 Int) (l0 l1 : Nat) (f : Num) : Num :=
  match C.mir with
  | none => f
  | some m => Num.sub f (C.gpart x w l0 l1 (gc C.F (Pt.vec' m) (C.nv x w) (C.qv x w) (C.uv x w)))

/-- The left side minus the multipliers. -/
def ineqN (l0 l1 : Nat) (L : List (List Contact)) (x w : V5 Int) : Num :=
  C.gopt x w l0 l1 (Num.scale (wt x w (C.d.sub C.df))
    (val C.F C.vs C.vm (C.nb x w C.b0) (C.nb x w C.b1) (C.nb x w C.b2) (C.qv x w) (C.uv x w) (fun e => hom x w (Deg.s C.E) (Deg.s e)) L))

/-- The support for one contact, where `B l` is `n × b_l`; and the inner vertex exists. -/
def sup (b T m : Nat) (B0 B1 B2 : Vec) (O : Int) (S : Vec) (t : Contact) : Bool :=
  Nat.blt t.i C.vs.length && nonneg C.F b T m (dif O S (Vec.lin t.c0 t.c1 t.c2 B0 B1 B2) (Pt.vec C.vm (C.vs.getD t.j default)) C.F)

/-- `(den s - lo) ^ p`, where `p` is the degree of the view in `s`. -/
def low (lo0 : Int) (x w : V5 Int) : Num :=
  ⟨Nat.pow (Nat.add C.den.x0 lo0.natAbs) C.dn.x0,
    Int.mul (pw (Int.sub (Int.mul (Int.ofNat C.den.x0) x.x0) (Int.mul lo0 w.x0)) C.dn.x0) (wt x w ⟨0, C.dn.x1, C.dn.x2, C.dn.x3, C.dn.x4⟩), 0, 0⟩

/-- The direction of the contact isn't 0. -/
def nonzero (b T m : Nat) (B0 B1 B2 : Vec) (g0 g1 g2 lo0 : Int) (x w : V5 Int) : Option Contact → Bool
  | none => false
  | some t => nonneg C.F b T m (Num.sub (Vec.dot C.F (Vec.lin t.c0 t.c1 t.c2 B0 B1 B2) (Vec.lin g0 g1 g2 (Pt.vec' C.b0) (Pt.vec' C.b1) (Pt.vec' C.b2))) (C.low lo0 x w))

/-- The conditions for the directions. -/
def dirs (b : Nat) (g0 g1 g2 : Int) (L : List (List Contact)) (lo0 : Int) (z : Int) (x w : V5 Int) : Bool :=
  allL (allC (C.sup b (mask b C.ds.size) (Nat.mul C.vs.length (mu C.B C.dn)) (C.nb x w C.b0) (C.nb x w C.b1) (C.nb x w C.b2) (ones z C.vs) (sums z C.vs))) L &&
    C.nonzero b (mask b C.ds.size) (mu C.B C.dn) (C.nb x w C.b0) (C.nb x w C.b1) (C.nb x w C.b2) g0 g1 g2 lo0 x w (first L)

/-- The test for a leaf. -/
def leafOk (b bs : Nat) (g0 g1 g2 : Int) (l0 l1 : Nat) (L : List (List Contact)) (lo hi : V5 Int) : Bool :=
  (Nat.blt 0 b && (Nat.blt 0 bs && Nat.ble L.length (Nat.succ C.E))) && (allL (bal 0 0 0) L &&
    (C.dirs bs g0 g1 g2 L lo.x0 (ys bs C.ds).x3 (pts lo hi (ys bs C.ds)) (wts C.den (ys bs C.ds)) &&
      nonneg C.F b (mask b C.d.size) (mu C.B C.d) (C.ineqN l0 l1 L (pts lo hi (ys b C.d)) (wts C.den (ys b C.d)))))

/-- The box is in a region. -/
def skipOk (R : List (List FTerm)) (x w : V5 Int) : Bool :=
  match R with
  | [] => true
  | p :: R => nonneg C.F C.br (mask C.br C.dr.size) (mu C.B C.dr) (evP x w C.dr p) && skipOk R x w

/-- The region `k`. -/
def region : Nat → List (List (List FTerm)) → Option (List (List FTerm))
  | _, [] => none
  | 0, R :: _ => some R
  | .succ k, _ :: L => region k L

/-! ### The conditions for a chart -/

/-- All degrees are at most `d`. -/
def degs (d : Deg) : List FTerm → Bool
  | [] => true
  | t :: l => t.e.le d && degs d l

/-- The test `p` for all polynomials. -/
def allP (p : List FTerm → Bool) : List (List FTerm) → Bool
  | [] => true
  | l :: L => p l && allP p L

/-- The test `p` for all polynomials of the regions. -/
def allR (p : List FTerm → Bool) : List (List (List FTerm)) → Bool
  | [] => true
  | l :: L => allP p l && allR p L

/-- The bound `m` for the vertices is correct. -/
def smallV (m : Nat) : List Pt → Bool
  | [] => true
  | v :: l => Nat.ble (Pt.size v) m && smallV m l

/-- The degrees, the denominators and the bound for the vertices are correct. -/
def good : Bool :=
  allP (degs C.dn) [C.n0, C.n1, C.n2] && (allP (degs C.du) [C.q, C.u0, C.u1, C.u2] && (allR (degs C.dr) C.regs &&
  ((Nat.beq C.dn.x3 0 && (Nat.beq C.dn.x4 0 && Nat.blt 0 C.br)) && ((C.df.le C.d && (C.mir.isNone || (C.dv.add C.dg).le C.d)) &&
  (smallV C.vm C.vs &&
  ((Nat.blt 0 C.den.x0 && (Nat.blt 0 C.den.x1 && (Nat.blt 0 C.den.x2 && (Nat.blt 0 C.den.x3 && Nat.blt 0 C.den.x4)))) && Deg.le C.den C.B))))))

/-- The test for a tree. -/
def run : Tree → V5 Int → V5 Int → Bool
  | .split i l r, lo, hi => run l lo (hi.put i (Local.mid (lo.at i) (hi.at i))) && run r (lo.put i (Local.mid (lo.at i) (hi.at i))) hi
  | .leaf b bs g0 g1 g2 l0 l1 c, lo, hi => C.leafOk b bs g0 g1 g2 l0 l1 c lo hi
  | .skip k, lo, hi =>
    match region k C.regs with
    | none => false
    | some R => C.skipOk R (pts lo hi (ys C.br C.dr)) (wts C.den (ys C.br C.dr))

/-- The complete test for a chart, with the root box and the tree. -/
def test (lo hi : V5 Int) (T : Tree) : Bool := C.good && ((inB C.B lo && inB C.B hi) && C.run T lo hi)

/-- The chart is correct on the root box. -/
def Ok (lo hi : V5 Int) : Prop := ∃ T, C.test lo hi T = true

end Chart
end Compact.Field

end
