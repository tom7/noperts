module

public import Compact.Region
public import Compact.Digits

@[expose] public section

/-!
# The checker

This file has only definitions. `Sound.lean` proves that the test is correct.

**Boxes.** All coordinates are integers over `den = 2 ^ 14`. The view is `(1, p, q)`. The quaternion `(t, u)` is in one of four charts: the coordinate that is largest is 1,
and the three others are `x`, `y`, `z`. In chart 0 it is `(1, x, y, z)`; in chart `i + 1` the entry `u i` is 1, and `t` is the coordinate at its place: `(x, 1, y, z)`,
`(y, x, 1, z)` and `(z, x, y, 1)`. A box is a product of five intervals: `p + 1` is in `[p0, p1] / den`, and the same for `q`, `x`, `y`, `z`.

**Leaves.** A leaf has at most eight contacts: vertices `v_s` of the inner copy, each with an integer vector `c_s`; the sum of the vectors is 0. If the solid has
symmetries (`S`), a leaf can have multipliers for the inequalities of the cell (`S.walls`): integers, with a sign, in multiples of `P.unit`. A box outside the cell is a leaf
without contacts.

The contacts enter in two ways: the directions `d_s = n × c_s` for the outer supports, and the matrix `∑ d_s v_sᵀ = n × ∑ c_s v_sᵀ` for the inner side. So the columns of
`∑ c_s v_sᵀ` are treated as three more vectors, and one cross product gives everything.

**Certificates.** A tree is a natural number, read from the lowest binary digits: three digits for the kind of the node, then its data, then its
subtrees. The boxes are computed from the root.

**Kernel arithmetic.** The kernel multiplies natural numbers of any size quickly, but each step of a program costs some microseconds. So all numbers of
the same kind for the corners of the box are the digits of one number. The base is a power of 2 that depends on the solid (`Lane`). A leaf is one computation with these numbers:
a digit for each corner view (4) and each corner of the box for the rotation (8). The corners suffice because the form is concave in each coordinate that varies; for the
coordinates of `u` that is a condition of the leaf, and up to three more digits for each corner view test it. The last step tests the leading binary digit of all 32 numbers.
Negative numbers are represented modulo a power of 2: `N1` stands for `-1` modulo `M1`. After adding half of the base to each digit all digits are positive.

Definitions with many arguments are used in place of `let`: the kernel computes an argument once, and finds it in a table afterwards.
-/

set_option linter.concreteInstances false -- `[Lane]` is a parameter without a type

namespace Compact

/-- The middle of an interval. -/
def Box.mid (x y : Nat) : Nat := Nat.shiftRight (Nat.add x y) 1

/-- The lower half of a box, for the split of axis `i`: 0 to 4 for `p`, `q`, `x`, `y`, `z`. -/
def Box.lo (b : Box) (i : Nat) : Box :=
  match i with
  | 0 => { b with p1 := Box.mid b.p0 b.p1 }
  | 1 => { b with q1 := Box.mid b.q0 b.q1 }
  | 2 => { b with x1 := Box.mid b.x0 b.x1 }
  | 3 => { b with y1 := Box.mid b.y0 b.y1 }
  | _ => { b with z1 := Box.mid b.z0 b.z1 }

/-- The upper half of a box. -/
def Box.hi (b : Box) (i : Nat) : Box :=
  match i with
  | 0 => { b with p0 := Box.mid b.p0 b.p1 }
  | 1 => { b with q0 := Box.mid b.q0 b.q1 }
  | 2 => { b with x0 := Box.mid b.x0 b.x1 }
  | 3 => { b with y0 := Box.mid b.y0 b.y1 }
  | _ => { b with z0 := Box.mid b.z0 b.z1 }

namespace Kernel

/-! ## Constants -/

/-- The size of the digits: the base is `2 ^ (top + 1)`, so `2 ^ top` is the leading binary digit. A solid with large coordinates needs a large base (`Solid.top`). -/
class Lane where
  top : Nat

export Lane (top)

variable [Lane]

/-- The digit number `i` begins here. -/
def L (i : Nat) : Nat := Nat.pow 2 (Nat.mul (Nat.succ top) i)

/-- The denominator of the coordinates of a box, `2 ^ 14`; its square; and twice the denominator, the largest coordinate. -/
def den : Nat := 16384
def denSq : Nat := 268435456
def den2 : Nat := 32768
/-- The digits with the value 1 at the places 1, 2, 3, 4 and 8. -/
def X1 : Nat := L 1
def X2 : Nat := L 2
def X3 : Nat := L 3
def X4 : Nat := L 4
def X8 : Nat := L 8
/-- The modulus: 32 digits for the directions of the contacts, and 12 for the matrix. -/
def M1 : Nat := L 44
/-- `-1` modulo `M1`. -/
def N1 : Nat := M1 - 1
/-- Ones for the four corner views. -/
def one4 : Nat := 1 + X1 + X2 + X3
/-- Ones for the corners of a rectangle. -/
def oneab : Nat := (1 + X4) * (1 + X8)
/-- Ones for half of the 32 digits: those with the lower end for `z`. -/
def one16 : Nat := one4 * oneab
/-- The step from the lower to the upper end for `z`. -/
def R1 : Nat := L 16
/-- Ones for all 32 digits. -/
def one32 : Nat := one16 * (1 + R1)
/-- Ones for the eight corners of the box for the rotation. -/
def one8 : Nat := oneab * (1 + R1)
/-- `den` in four digits. -/
def E4 : Nat := den * one4
/-- `-den` in four digits. -/
def nE4 : Nat := N1 * E4
/-- `-den`. -/
def negDen : Nat := N1 * den
/-- Ones for the corner views with `p = p0`, `p = p1`, `q = q0` and `q = q1`. -/
def p0c : Nat := 1 + X2
def p1c : Nat := X1 * p0c
def q0c : Nat := 1 + X1
def q1c : Nat := X2 * q0c
/-- The leading binary digit of 32 digits. -/
def T32 : Nat := 2 ^ top * one32
/-- The leading binary digit of the digits for `2 ^ k` vertices. -/
def tops (k : Nat) : Nat := match k with | 0 => T32 | .succ k => Nat.mul (tops k) (Nat.add 1 (L (Nat.mul 32 (Nat.pow 2 k))))
/-- The bias of the directions. -/
def beta32 : Nat := 2 ^ 34 * one32
/-- The bias of the directions and of the matrix. -/
def beta : Nat := beta32 + 2 ^ top * one4 * (L 32 + L 36 + L 40)

section
variable (Q : Points)

/-- A coordinate plus `m`. -/
def sh (x : Int) : Nat := Int.toNat (Int.add x (Int.ofNat Q.m))
/-- Coordinate `i` of the vertices plus `m`. The last vertex is repeated, until there are `2 ^ bits`. -/
def Kv (i : Nat) : Nat := pk (Nat.mul (Nat.succ top) 32) (2 ^ Q.bits) fun j => sh Q (coord i (pick Q.pts j))
/-- The bias `6 m - x - y - z` for the vertex `(x, y, z)`: then the bias of the directions has the same effect for all vertices. -/
def Kc : Nat := pk (Nat.mul (Nat.succ top) 32) (2 ^ Q.bits) fun j => (6 * Q.m - (sh Q (pick Q.pts j).1 + sh Q (pick Q.pts j).2.1 + sh Q (pick Q.pts j).2.2)) * beta32
/-- Minus the bias in the sum of the eight supports. -/
def hoff : Nat := N1 * (8 * (6 * Q.m * 2 ^ 34) * one4)
/-- The coordinates of a vertex plus `m`, at the places for the matrix. -/
def mat (v : Pt) : Nat := sh Q v.1 * L 32 + sh Q v.2.1 * L 36 + sh Q v.2.2 * L 40

end

/-! ## Outer supports -/

/-- `x - y` modulo `M1`. -/
def sb (x y : Nat) : Nat := Nat.add x (Nat.mul N1 y)

/-- The steps of `mx`: `T` becomes the mask of the places where `x` is larger, and `u` is `x - y` there. -/
def mx2 (y u t : Nat) : Nat := Nat.add y (Nat.land u (Nat.sub t (Nat.shiftRight t top)))
def mx1 (y u T : Nat) : Nat := mx2 y u (Nat.land u T)
/-- The larger digit at each place, for digits less than `2 ^ top`. The digits of `T` are `2 ^ top`. -/
def mx (x y T : Nat) : Nat := mx1 y (Nat.sub (Nat.lor x T) y) T
/-- The larger digits of the upper and the lower half, with `m` digits each. -/
def half (v m T : Nat) : Nat := mx (Nat.shiftRight v (Nat.mul (Nat.succ top) m)) (Nat.mod v (L m)) T
/-- The sum of the upper and the lower half, with `m` digits each. -/
def hadd (v m : Nat) : Nat := Nat.add (Nat.shiftRight v (Nat.mul (Nat.succ top) m)) (Nat.mod v (L m))
/-- The largest digits over `2 ^ k` vertices. -/
def maxes (k : Nat) : Nat → Nat := Nat.rec (fun v => v) (fun k rec v => rec (half v (Nat.mul 32 (Nat.pow 2 k)) (tops k))) k
/-- The sum of the outer supports. `D0`, `D1`, `D2` are the coordinates of the eight directions for all corner views. -/
def supp (Q : Points) (D0 D1 D2 : Nat) : Nat :=
  hadd (hadd (hadd (maxes Q.bits (Nat.add (Nat.add (Nat.mul D0 (Kv Q 0)) (Nat.mul D1 (Kv Q 1))) (Nat.add (Nat.mul D2 (Kv Q 2)) (Kc Q)))) 16) 8) 4
/-- `n₁ C₂ - n₂ C₁`, with positive digits: a coordinate of the cross product, for the contacts and for the columns of the matrix. -/
def crb (n1 C2 n2 C1 : Nat) : Nat := Nat.mod (Nat.add (sb (Nat.mul n1 C2) (Nat.mul n2 C1)) beta) M1
/-- The part of it for the contacts. -/
def dirs (E : Nat) : Nat := Nat.mod E (L 32)
/-- The part of it for column `l` of the matrix, without the bias. -/
def wmat (E l : Nat) : Nat := Nat.add (Nat.mod (Nat.shiftRight E (Nat.mul (Nat.succ top) (Nat.add 32 (Nat.mul 4 l)))) X4) (N1 * (2 ^ top * one4))

/-! ## The corners for the rotation -/

/-- The values of the first, second and third coordinate at the eight corners. -/
def lx (x0 x1 : Nat) : Nat := Nat.mul (Nat.add x0 (Nat.mul x1 X4)) (Nat.mul (1 + X8) (1 + R1))
def ly (y0 y1 : Nat) : Nat := Nat.mul (Nat.add y0 (Nat.mul y1 X8)) (Nat.mul (1 + X4) (1 + R1))
def lz (z0 z1 : Nat) : Nat := Nat.mul (Nat.add z0 (Nat.mul z1 R1)) oneab

/-- The products of the coordinates `(t, u)` of the quaternion, from those of the coordinates `(e, x, y, z)` of the chart (`e` is the one that is `den`). -/
def prods1 (c ee ex ey ez xx xy xz yy yz zz : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  match c with
  | 0 => k ee ex ey ez xx xy xz yy yz zz
  | 1 => k xx ex xy xz ee ey ez yy yz zz
  | 2 => k yy xy ey yz xx ex xz ee ez zz
  | .succ (.succ (.succ _)) => k zz xz yz ez xx xy ex yy ey ee

/-- The products `t²`, `t u₀`, `t u₁`, `t u₂`, `u₀²`, `u₀ u₁`, `u₀ u₂`, `u₁²`, `u₁ u₂`, `u₂²` at the corners. The ends of the intervals have their signs here. -/
def prods (c x0 x1 y0 y1 z0 z1 : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  prods1 c (Nat.mul denSq one8) (Nat.mul den (lx x0 x1)) (Nat.mul den (ly y0 y1)) (Nat.mul den (lz z0 z1))
    (lx (Nat.mul x0 x0) (Nat.mul x1 x1)) (Nat.mul (Nat.mul (Nat.add x0 (Nat.mul x1 X4)) (Nat.add y0 (Nat.mul y1 X8))) (1 + R1))
    (Nat.mul (Nat.mul (Nat.add x0 (Nat.mul x1 X4)) (Nat.add z0 (Nat.mul z1 R1))) (1 + X8))
    (ly (Nat.mul y0 y0) (Nat.mul y1 y1)) (Nat.mul (Nat.mul (Nat.add y0 (Nat.mul y1 X8)) (Nat.add z0 (Nat.mul z1 R1))) (1 + X4))
    (lz (Nat.mul z0 z0) (Nat.mul z1 z1)) k

/-- `|x - o|`. -/
def dist (x o : Nat) : Nat := Nat.add (Nat.sub x o) (Nat.sub o x)

/-- `t`, `u₀`, `u₁`, `u₂` and `|t|` at the corners. -/
def lins (c x0 x1 y0 y1 z0 z1 : Nat) (k : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  match c with
  | 0 => k (Nat.mul den one8) (lx (Nat.add x0 negDen) (Nat.add x1 negDen)) (ly (Nat.add y0 negDen) (Nat.add y1 negDen)) (lz (Nat.add z0 negDen) (Nat.add z1 negDen)) (Nat.mul den one8)
  | 1 => k (lx (Nat.add x0 negDen) (Nat.add x1 negDen)) (Nat.mul den one8) (ly (Nat.add y0 negDen) (Nat.add y1 negDen)) (lz (Nat.add z0 negDen) (Nat.add z1 negDen))
      (lx (dist x0 den) (dist x1 den))
  | 2 => k (ly (Nat.add y0 negDen) (Nat.add y1 negDen)) (lx (Nat.add x0 negDen) (Nat.add x1 negDen)) (Nat.mul den one8) (lz (Nat.add z0 negDen) (Nat.add z1 negDen))
      (ly (dist y0 den) (dist y1 den))
  | .succ (.succ (.succ _)) =>
    k (lz (Nat.add z0 negDen) (Nat.add z1 negDen)) (lx (Nat.add x0 negDen) (Nat.add x1 negDen)) (ly (Nat.add y0 negDen) (Nat.add y1 negDen)) (Nat.mul den one8)
      (lz (dist z0 den) (dist z1 den))

/-! ## The test -/

/-- All 32 digits are at least 0. -/
def nn (x : Nat) : Bool := Nat.beq T32 (Nat.land (Nat.mod (Nat.add x T32) M1) T32)

/-- A quadratic form in `(t, u)`. -/
def quad (tt t0 t1 t2 a00 a01 a02 a11 a12 a22 gt g0 g1 g2 g00 g01 g02 g11 g12 g22 : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul tt gt) (Nat.add (Nat.mul a00 g00) (Nat.add (Nat.mul a11 g11) (Nat.mul a22 g22))))
    (Nat.mul 2 (Nat.add (Nat.add (Nat.mul t0 g0) (Nat.add (Nat.mul t1 g1) (Nat.mul t2 g2))) (Nat.add (Nat.mul a01 g01) (Nat.add (Nat.mul a02 g02) (Nat.mul a12 g12)))))

/-- The square coefficients of the coordinates of `u` that vary in chart `c`. (In chart `i + 1`, `u i` is constant.) -/
def squares (c g00 g11 g22 : Nat) : Nat :=
  match c with
  | 0 => Nat.add g00 (Nat.add (Nat.mul X4 g11) (Nat.mul X8 g22))
  | 1 => Nat.add g11 (Nat.mul X4 g22)
  | 2 => Nat.add g00 (Nat.mul X4 g22)
  | .succ (.succ (.succ _)) => Nat.add g00 (Nat.mul X4 g11)

/-- The form is at least 0 at all corners, together with the contribution `ex` of the multipliers, and its square coefficients aren't positive. -/
def test3 (c x0 x1 y0 y1 z0 z1 ex gt g0 g1 g2 g00 g01 g02 g11 g12 g22 : Nat) : Bool :=
  prods c x0 x1 y0 y1 z0 z1 (fun tt t0 t1 t2 a00 a01 a02 a11 a12 a22 =>
    nn (Nat.add ex (Nat.mul den2 (quad tt t0 t1 t2 a00 a01 a02 a11 a12 a22 gt g0 g1 g2 g00 g01 g02 g11 g12 g22)))) &&
  nn (Nat.mul N1 (squares c g00 g11 g22))

/-- The coefficients of the form. Here `nh` is minus the outer side, and `nu = nh - 1`: the form is lowered by `|u|²`, so it is positive for all poses except the
identity, and some direction isn't 0. -/
def test2 (c x0 x1 y0 y1 z0 z1 ex W00 W11 W22 W01 W10 W02 W20 W12 W21 nh nu : Nat) : Bool :=
  test3 c x0 x1 y0 y1 z0 z1 ex (Nat.add (Nat.add W00 (Nat.add W11 W22)) nh) (sb W21 W12) (sb W02 W20) (sb W10 W01)
    (Nat.add (sb W00 (Nat.add W11 W22)) nu) (Nat.add W01 W10) (Nat.add W02 W20) (Nat.add (sb W11 (Nat.add W00 W22)) nu) (Nat.add W12 W21)
    (Nat.add (sb W22 (Nat.add W00 W11)) nu)

/-- `E0`, `E1`, `E2` are the coordinates of the cross products, `nh` is minus the outer side. -/
def test1 (c x0 x1 y0 y1 z0 z1 ex E0 E1 E2 nh : Nat) : Bool :=
  test2 c x0 x1 y0 y1 z0 z1 ex (wmat E0 0) (wmat E1 1) (wmat E2 2) (wmat E0 1) (wmat E1 0) (wmat E0 2) (wmat E2 0) (wmat E1 2) (wmat E2 1) nh
    (Nat.add nh (Nat.mul N1 one4))

/-- The leaf for the cross products `E0`, `E1`, `E2`. The ends of the intervals have their signs. -/
def leaf2 (Q : Points) (c x0 x1 y0 y1 z0 z1 ex E0 E1 E2 : Nat) : Bool :=
  test1 c x0 x1 y0 y1 z0 z1 ex E0 E1 E2 (Nat.mul N1 (Nat.add (supp Q (dirs E0) (dirs E1) (dirs E2)) (hoff Q)))

/-! ## Reading the contacts -/

/-- Digit `i` of `D` in the base `2 ^ b`. -/
def fld (D b i : Nat) : Nat := Nat.mod (Nat.shiftRight D (Nat.mul b i)) (Nat.pow 2 b)

/-- Add `W` times the vector with the digits `c`. A coordinate has `w` digits, and `no` stands for `-2 ^ (w - 1)`. -/
def add3 (w no c W C0 C1 C2 : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  k (Nat.add C0 (Nat.mul (Nat.add (fld c w 0) no) W)) (Nat.add C1 (Nat.mul (Nat.add (fld c w 1) no) W)) (Nat.add C2 (Nat.mul (Nat.add (fld c w 2) no) W))

/-- Read the vector for the vertex `v`, and put it at the place `j`. There it has a digit 1 for the direction and the coordinates of `v` for the matrix; `base` is the same for
the vertex at the place 0. The vector is subtracted there, so the sum stays 0. -/
def contact (Q : Points) (w no base : Nat) (v : Pt) (j D C0 C1 C2 : Nat) (k : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  match j with
  | 0 => false
  | .succ j => add3 w no (Nat.mod D (Nat.pow 2 (Nat.mul 3 w))) (sb (Nat.add (L (Nat.mul 4 (Nat.succ j))) (mat Q v)) base) C0 C1 C2
      (k j (Nat.shiftRight D (Nat.mul 3 w)))

/-- Read the contacts for the vertices in the list `l`. `m` has a binary digit for each vertex, and `j` is the number of free places. -/
def contacts (Q : Points) (w no base : Nat) (k : Nat → Nat → Nat → Nat → Bool) (l : List Pt) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ D C0 C1 C2 => k D C0 C1 C2)
    (fun v _ rec m j D C0 C1 C2 => match Nat.mod m 2 with
      | 0 => rec (Nat.shiftRight m 1) j D C0 C1 C2
      | .succ _ => contact Q w no base v j D C0 C1 C2 (rec (Nat.shiftRight m 1))) l

/-- Read `n` contacts. `m` has the numbers of the vertices, with `Q.bits` digits each. -/
def contactsAt (Q : Points) (w no base : Nat) (k : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ D C0 C1 C2 => k D C0 C1 C2)
    (fun _ rec m j D C0 C1 C2 => contact Q w no base (pick Q.pts (Nat.mod m (Nat.pow 2 Q.bits))) j D C0 C1 C2 (rec (Nat.shiftRight m Q.bits)))

/-! ## Multipliers -/

/-- An integer modulo `M1`. -/
def zn (x : Int) : Nat := match x with | .ofNat n => n | .negSucc n => Nat.mul N1 (Nat.succ n)

/-- What the multipliers sum up to: the vector `a` for the rotations, the quaternion `m` for the others, and the sums `av`, `mv` of the absolute values. -/
structure Sums where
  (a0 a1 a2 av m0 m1 m2 m3 mv : Nat)

/-- Add the inequality `w` with the multiplier `v`; `d` is the absolute value. -/
def Sums.add (s : Sums) (v d : Nat) (w : Wall) : Sums :=
  match w with
  | .turn a k => { s with
      a0 := Nat.add s.a0 (Nat.mul v (zn a.1)), a1 := Nat.add s.a1 (Nat.mul v (zn a.2.1)), a2 := Nat.add s.a2 (Nat.mul v (zn a.2.2)), av := Nat.add s.av (Nat.mul d k) }
  | .flip m₀ m k => { s with
      m0 := Nat.add s.m0 (Nat.mul v (zn m₀)), m1 := Nat.add s.m1 (Nat.mul v (zn m.1)), m2 := Nat.add s.m2 (Nat.mul v (zn m.2.1)), m3 := Nat.add s.m3 (Nat.mul v (zn m.2.2)),
      mv := Nat.add s.mv (Nat.mul d k) }

/-- Read the multipliers for the inequalities in the list: `m` has a binary digit for each of them. A multiplier has `w` digits, and `o = 2 ^ (w - 1)` stands for 0. -/
def sums (w o : Nat) (k : Nat → Sums → Bool) (l : List Wall) : Nat → Nat → Sums → Bool :=
  List.rec (fun _ D s => k D s)
    (fun a _ rec m D s => match Nat.mod m 2 with
      | 0 => rec (Nat.shiftRight m 1) D s
      | .succ _ => rec (Nat.shiftRight m 1) (Nat.shiftRight D w) (s.add (Nat.add (fld D w 0) (Nat.mul N1 o)) (dist (fld D w 0) o) a)) l

/-- Read all multipliers. If there are more than four inequalities, the digits for `m` come first. -/
def mults (W : List Wall) (D w o : Nat) (k : Nat → Sums → Bool) : Bool :=
  match Nat.ble W.length 4 with
  | true => sums w o k W 15 D ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | false => sums w o k W (Nat.mod D (Nat.pow 2 W.length)) (Nat.shiftRight D W.length) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The contribution of the multipliers. `nq` are the squares `d |n|²`, where `d` is `Symmetry.rad`; `al` is about `den² / (√d |n|)`. (`al x² + den⁴ / al ≥ 2 den² x`.) -/
def ext (n1 n2 nq : Nat) (s : Sums) (al T U0 U1 U2 AT : Nat) : Nat :=
  Nat.add (Nat.mul 536870912 (Nat.add (Nat.mul T (Nat.add (Nat.mul s.m1 E4) (Nat.add (Nat.mul s.m2 n1) (Nat.mul s.m3 n2))))
      (Nat.add (Nat.mul U0 (Nat.add (Nat.mul (Nat.add s.a0 s.m0) E4) (sb (Nat.mul s.m2 n2) (Nat.mul s.m3 n1))))
        (Nat.add (Nat.mul U1 (Nat.add (Nat.mul (Nat.add s.a1 s.m3) E4) (sb (Nat.mul s.m0 n1) (Nat.mul s.m1 n2))))
          (Nat.mul U2 (Nat.add (Nat.mul (sb s.a2 s.m2) E4) (Nat.add (Nat.mul s.m1 n1) (Nat.mul s.m0 n2))))))))
    (Nat.mul (Nat.mul N1 AT)
      (Nat.add (Nat.mul (Nat.add (Nat.mul 8796093022208 s.av) (Nat.mul (Nat.mul denSq s.mv) (Nat.add (Nat.div denSq al) 1))) one4) (Nat.mul (Nat.mul s.mv al) nq)))

/-! ## Leaves -/

/-- `x` for the four corner views, minus `den`. -/
def pack (x0 x1 c0 c1 : Nat) : Nat := Nat.add nE4 (Nat.add (Nat.mul x0 c0) (Nat.mul x1 c1))
/-- `(x - den)²` for the four corner views. -/
def packsq (x0 x1 c0 c1 : Nat) : Nat := Nat.add (Nat.mul (Nat.mul (dist x0 den) (dist x0 den)) c0) (Nat.mul (Nat.mul (dist x1 den) (dist x1 den)) c1)

/-- `p`, `q` and `p² + q²` for the four corner views. If the domain is `q ≤ p` and the box meets the diagonal `p = q`, two corners can move to the diagonal. -/
def views (sym : Bool) (p0 p1 q0 q1 : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  match sym && (Nat.ble p0 q0 && Nat.ble q1 p1) with
  | true => k (Nat.add (pack q0 q1 1 X2) (Nat.mul p1 p1c)) (pack q0 q1 q0c q1c)
      (Nat.add (Nat.add (packsq q0 q1 1 X2) (packsq p1 den p1c 0)) (packsq q0 q1 q0c q1c))
  | false => match sym && (Nat.ble q0 p0 && Nat.ble p1 q1) with
    | true => k (pack p0 p1 p0c p1c) (Nat.add (pack p0 p1 X2 X3) (Nat.mul q0 q0c))
        (Nat.add (packsq p0 p1 p0c p1c) (Nat.add (packsq p0 p1 X2 X3) (packsq q0 den q0c 0)))
    | false => k (pack p0 p1 p0c p1c) (pack q0 q1 q0c q1c) (Nat.add (packsq p0 p1 p0c p1c) (packsq q0 q1 q0c q1c))

/-- The test of a leaf on one list of the vertices. `read` reads the contacts, and the digits after the first `h` are: the number of the vertex with minus the sum, the number
`w - 1` (4 digits), and the vectors. -/
def leaf1 (Q : Points) (c n1 n2 : Nat) (b : Box) (D ex : Nat) (k : Nat → Bool) (h : Nat)
    (read : Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  let e := Nat.mod (Nat.shiftRight D (Nat.add h Q.bits)) 16
  read (Nat.add e 1) (Nat.mul N1 (Nat.pow 2 e)) (Nat.add 1 (mat Q (pick Q.pts (Nat.mod (Nat.shiftRight D h) (Nat.pow 2 Q.bits)))))
    (fun D' C0 C1 C2 => leaf2 Q c (Nat.add b.x0 negDen) (Nat.add b.x1 negDen) (Nat.add b.y0 negDen) (Nat.add b.y1 negDen) (Nat.add b.z0 negDen) (Nat.add b.z1 negDen) ex
      (crb n1 C2 n2 C1) (crb n2 C0 E4 C2) (crb E4 C1 n1 C0) && k D')
    7 (Nat.shiftRight D (Nat.add h (Nat.add Q.bits 4))) 0 0 0

/-- The same, for one of the two encodings of the set of vertices: a binary digit for each vertex; or how many there are (3 digits), and their numbers. -/
def leafOn (Q : Points) (listed : Bool) (c n1 n2 : Nat) (b : Box) (D ex : Nat) (k : Nat → Bool) : Bool :=
  match listed with
  | false => leaf1 Q c n1 n2 b D ex k Q.pts.length fun w no base k => contacts Q w no base k Q.pts (Nat.mod D (Nat.pow 2 Q.pts.length))
  | true => leaf1 Q c n1 n2 b D ex k (Nat.add 3 (Nat.mul Q.bits (Nat.mod D 8))) fun w no base k => contactsAt Q w no base k (Nat.mod D 8) (Nat.shiftRight D 3)

/-- The part of a leaf that belongs to the contacts, tested on all lists of the vertices. -/
def leaf (P : Solid) (c n1 n2 : Nat) (b : Box) (D ex : Nat) (k : Nat → Bool) : Bool :=
  P.more.rec true (fun l _ rec => leafOn ⟨l, P.m⟩ P.listed c n1 n2 b D ex (fun _ => true) && rec) && leafOn P.toPoints P.listed c n1 n2 b D ex k

/-- `d (den² + p² + q²)`. -/
def sqs (d R : Nat) : Nat := Nat.mul d (Nat.add (Nat.mul denSq one4) R)

/-- The number `al` for the digit `i` of the certificate. The range fits the views of the domain: `den² / (√d |n|)` is between `den / √(3 d)` and `den / √d`. -/
def slope (d i : Nat) : Nat :=
  match d with
  | 1 => Nat.add 9984 (Nat.mul 480 i)
  | _ => Nat.add 6656 (Nat.mul 320 i)

/-- A leaf without multipliers. -/
def leafA (P : Solid) (sym : Bool) (c D : Nat) (k : Nat → Bool) (b : Box) : Bool :=
  views sym b.p0 b.p1 b.q0 b.q1 (fun n1 n2 _ => leaf P c n1 n2 b D 0 k)

/-- A leaf with multipliers: the number `w - 1` (4 digits), the multipliers, a number for `al` (4 digits), and the contacts. -/
def leafB (P : Solid) (S : Symmetry) (c D : Nat) (k : Nat → Bool) (b : Box) : Bool :=
  views S.sorted b.p0 b.p1 b.q0 b.q1 (fun n1 n2 R => lins c b.x0 b.x1 b.y0 b.y1 b.z0 b.z1 (fun T U0 U1 U2 AT =>
    mults S.walls (Nat.shiftRight D 4) (Nat.add (Nat.mod D 16) 1) (Nat.pow 2 (Nat.mod D 16)) (fun D s =>
      leaf P c n1 n2 b (Nat.shiftRight D 4) (Nat.mul P.unit (ext n1 n2 (sqs S.rad R) s (slope S.rad (Nat.mod D 16)) T U0 U1 U2 AT)) k)))

/-! ## Regions -/

/-- `0 ≤ A + B p + C q` at the four corner views. -/
def viewRow (n1 n2 : Nat) (x : Int × Int × Int) : Bool :=
  nn (Nat.add (Nat.mul (zn x.1) E4) (Nat.add (Nat.mul (zn x.2.1) n1) (Nat.mul (zn x.2.2) n2)))

/-- `|A₀ x + A₁ y + A₂ z| ≤ B` at a corner. -/
def rotCorner (r : Int × Int × Int × Int) (x y z : Nat) : Bool :=
  Nat.ble (Int.natAbs (r.1 * ((x : Int) - 16384) + r.2.1 * ((y : Int) - 16384) + r.2.2.1 * ((z : Int) - 16384))) (Nat.mul (Int.toNat r.2.2.2) den)

/-- An inequality for the rotation, for the box. -/
def rotRow (b : Box) (r : Int × Int × Int × Int) : Bool :=
  (rotCorner r b.x0 b.y0 b.z0 && rotCorner r b.x1 b.y0 b.z0 && (rotCorner r b.x0 b.y1 b.z0 && rotCorner r b.x1 b.y1 b.z0)) &&
    (rotCorner r b.x0 b.y0 b.z1 && rotCorner r b.x1 b.y0 b.z1 && (rotCorner r b.x0 b.y1 b.z1 && rotCorner r b.x1 b.y1 b.z1))

/-- The least value of `c x` for `x` in an interval. -/
def leastTerm (c : Int) (lo hi : Nat) : Int :=
  match c with
  | .ofNat _ => c * ((lo : Int) - 16384)
  | .negSucc _ => c * ((hi : Int) - 16384)

/-- `A + B p + C q + D₀ x + D₁ y + D₂ z` isn't negative in the box. -/
def mixedRow (b : Box) (r : Pt × Pt) : Bool :=
  match r.1.1 * 16384 + leastTerm r.1.2.1 b.p0 b.p1 + leastTerm r.1.2.2 b.q0 b.q1 + leastTerm r.2.1 b.x0 b.x1 + leastTerm r.2.2.1 b.y0 b.y1 + leastTerm r.2.2.2 b.z0 b.z1 with
  | .ofNat _ => true
  | .negSucc _ => false

/-- The box is in the region. -/
def inRegion (sym : Bool) (R : Region) (b : Box) : Bool :=
  R.rot.all (rotRow b) && R.mixed.all (mixedRow b) && views sym b.p0 b.p1 b.q0 b.q1 (fun n1 n2 _ => R.view.all (viewRow n1 n2))

/-- The box is in region `i` of the list. The regions are in chart 0. -/
def handled (S : Symmetry) (T : List Region) (c i : Nat) (b : Box) : Bool :=
  match c with
  | 0 => T.rec (fun _ => false) (fun R _ rec i => match i with | 0 => inRegion S.sorted R b | .succ i => rec i) i
  | _ => false

/-- `A + B p + C q` is negative at a corner of the view rectangle. -/
def rowNeg (r : Pt) (p q : Nat) : Bool :=
  match r.1 * 16384 + r.2.1 * ((p : Int) - 16384) + r.2.2 * ((q : Int) - 16384) with
  | .ofNat _ => false
  | .negSucc _ => true

/-- No view of the box is in the domain. (The upper end of the range of `p` belongs to the next box.) -/
def outside (S : Symmetry) (b : Box) : Bool :=
  (S.sorted && (Nat.ble b.p1 b.q0 && Nat.ble (Nat.add b.q0 1) den2)) ||
    S.rows.any fun r => (rowNeg r b.p0 b.q0 && rowNeg r b.p0 b.q1) && (rowNeg r b.p1 b.q0 && rowNeg r b.p1 b.q1)

/-! ## The tree -/

/-- One node. The kinds are: split an axis in the middle (0 to 4), a leaf without and with multipliers (5, 6), and 7 with one more digit: a box
outside of the domain (0), or a box in a region (1; the number of the region has 12 digits). -/
def node (P : Solid) (S : Symmetry) (T : List Region) (c : Nat) (rec : Nat → (Nat → Bool) → Box → Bool) (D : Nat) (k : Nat → Bool) (b : Box) : Bool :=
  match Nat.mod D 8 with
  | 5 => leafA P S.sorted c (Nat.shiftRight D 3) k b
  | 6 => leafB P S c (Nat.shiftRight D 3) k b
  | 7 => match Nat.mod (Nat.shiftRight D 3) 2 with
    | 0 => outside S b && k (Nat.shiftRight D 4)
    | .succ _ => handled S T c (Nat.mod (Nat.shiftRight D 4) 4096) b && k (Nat.shiftRight D 16)
  | i => rec (Nat.shiftRight D 3) (fun D => rec D k (b.hi i)) (b.lo i)

/-- Check a tree of depth less than `fuel`; then continue with the rest of the digits. -/
def run (P : Solid) (S : Symmetry) (T : List Region) (c : Nat) (fuel : Nat) : Nat → (Nat → Bool) → Box → Bool :=
  Nat.rec (fun _ _ _ => false) (fun _ rec => node P S T c rec) fuel

/-- The numbers of a region are small enough for the test. -/
def smallRegion (R : Region) : Bool :=
  R.view.all (fun x => let B := Nat.pow 2 64
    Nat.ble x.1.natAbs B && (Nat.ble x.2.1.natAbs B && Nat.ble x.2.2.natAbs B)) && R.rot.all (fun x => decide (0 ≤ x.2.2.2))

/-- The intervals of the box are in order. -/
def ordered (b : Box) : Bool :=
  (Nat.ble b.p0 b.p1 && Nat.ble b.p1 den2) && (Nat.ble b.q0 b.q1 && Nat.ble b.q1 den2) && (Nat.ble b.x0 b.x1 && Nat.ble b.x1 den2) &&
    (Nat.ble b.y0 b.y1 && Nat.ble b.y1 den2) && (Nat.ble b.z0 b.z1 && Nat.ble b.z1 den2)

-- Only for the elaborator, which should not compute these numbers.
attribute [irreducible] L M1 N1 Kv Kc hoff mat T32 beta32 beta R1 X1 X2 X3 X4 X8

end Kernel

open Kernel in
/-- **The test of a box** in chart `c`. The certificate `D` is a tree of depth less than `fuel`. -/
def check (P : Solid) (S : Symmetry) (T : List Region) (c : Nat) (b : Box) (fuel D : Nat) : Bool :=
  let _ : Lane := ⟨P.top⟩
  (Nat.blt c 4 && ordered b && T.all smallRegion) && run P S T c fuel D (fun D => Nat.beq D 0) b

end Compact

end
