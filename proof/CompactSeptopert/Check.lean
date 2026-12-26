module

public import CompactSeptopert.Solid

@[expose] public section

/-!
# The checker

This file has only definitions. `Sound.lean` proves that the test is correct.

**Boxes.** All coordinates are integers over `S = 2 ^ 14`. The view is `(1, p, q)`. The quaternion `(t, u)` is in one of four charts: the coordinate that is largest is 1,
and the three others are `x`, `y`, `z`. In chart 0 it is `(1, x, y, z)`; in chart `i + 1` the entry `u i` is 1, and `t` is the coordinate at its place: `(x, 1, y, z)`,
`(y, x, 1, z)` and `(z, x, y, 1)`. A box is a product of five intervals: `p + 1` is in `[p0, p1] / S`, and the same for `q`, `x`, `y`, `z`.

**Leaves.** A leaf has an integer vector `c_s` for each inner vertex `s` (many are 0; the sum is 0), and multipliers for the inequalities of the cell:
integers `v0` for `±(u₀ + u₁ + u₂) ≤ |t|` and `v1`, `v2`, `v3` for the three mirrors (the signs are those of the inequalities).
A box outside the cell is a leaf without contacts.

**Certificates.** A tree is a natural number, read from the lowest binary digits: three digits for the kind of the node, then its data, then its
subtrees. The boxes are computed from the root.

**Kernel arithmetic.** The kernel multiplies natural numbers of any size quickly, but each step of a program costs some microseconds. So all numbers of
the same kind for the corners of the box are the digits of one number, in base `2 ^ 112`. A leaf is one computation with these numbers:
a digit for each corner view (4) and each corner of the box for the rotation (8). The corners suffice because the form is concave in each coordinate; for the coordinates
of `u` that is a condition of the leaf, and three more digits for each corner view test it. The last step tests the leading binary digit of all 32 numbers.
Negative numbers are represented modulo a power of 2: `N1` stands for `-1` modulo `M1`. After adding `2 ^ 111` to each digit all digits are positive.

Definitions with many arguments are used in place of `let`: the kernel computes an argument once, and finds it in a table afterwards.
-/

namespace CompactSeptopert.Kernel

/-! ## Constants -/

/-- `2 ^ (112 i)`. -/
def L (i : Nat) : Nat := Nat.pow 2 (Nat.mul 112 i)

def S : Nat := 16384
def SS : Nat := 268435456
def S2' : Nat := 32768
def X1 : Nat := L 1
def X2 : Nat := L 2
def X3 : Nat := L 3
def X4 : Nat := L 4
def X8 : Nat := L 8
def M1 : Nat := L 32
/-- `-1` modulo `M1`. -/
def N1 : Nat := M1 - 1
def one4 : Nat := 1 + X1 + X2 + X3
/-- Ones for the corners of a rectangle. -/
def oneab : Nat := (1 + X4) * (1 + X8)
def one16 : Nat := one4 * oneab
def R1 : Nat := L 16
def one32 : Nat := one16 * (1 + R1)
/-- Ones for the eight corners of the box for the rotation. -/
def one8 : Nat := oneab * (1 + R1)
def E4 : Nat := S * one4
/-- `-S` in four digits. -/
def nE4 : Nat := N1 * E4
/-- `-S`. -/
def nS : Nat := N1 * S
def p0c : Nat := 1 + X2
def p1c : Nat := X1 * p0c
def q0c : Nat := 1 + X1
def q1c : Nat := X2 * q0c
/-- The bias of a coordinate of a direction, `2 ^ 34`. -/
def beta32 : Nat := 17179869184 * one32
def J (j : Nat) : Nat := L (32 * j)

section
variable [S : Solid]

/-- A coordinate plus `m`. -/
def sh (x : Int) : Nat := Int.toNat (Int.add x (Int.ofNat S.m))
def vA : Nat := sh S.a
def vB : Nat := sh S.b
def vC : Nat := sh S.c
def vD : Nat := sh S.d
def vE : Nat := sh S.e
/-- One coordinate of the vertices plus `m`, for the outer supports. The last vertex is there twice. -/
def K0 : Nat := vA * J 0 + vB * J 1 + vB * J 2 + vC * J 3 + vD * J 4 + vD * J 5 + vE * J 6 + vE * J 7
def K1 : Nat := vB * J 0 + vA * J 1 + vB * J 2 + vD * J 3 + vC * J 4 + vD * J 5 + vE * J 6 + vE * J 7
def K2 : Nat := vB * J 0 + vB * J 1 + vA * J 2 + vD * J 3 + vD * J 4 + vC * J 5 + vE * J 6 + vE * J 7
/-- The bias `6 m - x - y - z` for the vertex `(x, y, z)`: then the bias of the directions has the same effect for all vertices. -/
def Kc : Nat := beta32 * ((6 * S.m - (vA + 2 * vB)) * (J 0 + J 1 + J 2) + (6 * S.m - (vC + 2 * vD)) * (J 3 + J 4 + J 5) + (6 * S.m - 3 * vE) * (J 6 + J 7))
/-- One coordinate of the vertices in reverse order, for the inner vertices. -/
def I0 : Nat := vA * L 28 + vB * L 24 + vB * L 20 + vC * L 16 + vD * L 12 + vD * L 8 + vE * L 4 + vE * L 0
def I1 : Nat := vB * L 28 + vA * L 24 + vB * L 20 + vD * L 16 + vC * L 12 + vD * L 8 + vE * L 4 + vE * L 0
def I2 : Nat := vB * L 28 + vB * L 24 + vA * L 20 + vD * L 16 + vD * L 12 + vC * L 8 + vE * L 4 + vE * L 0
/-- The biases in the sums over the contacts. -/
def hoff : Nat := N1 * (824633720832 * S.m * one4)
def woff : Nat := N1 * (17179869184 * (vA + 2 * vB + (vC + 2 * vD) + 2 * vE) * one4)
end
def b4 : Nat := 448
def b8 : Nat := 896
def b16 : Nat := 1792
def b28 : Nat := 3136
def b32 : Nat := 3584
def b64 : Nat := 7168
def b128 : Nat := 14336
def T32 : Nat := 2 ^ 111 * one32
def T64 : Nat := T32 * (1 + L 32)
def T128 : Nat := T64 * (1 + L 64)

/-! ## Outer supports -/

variable [Solid]

/-- `x - y` modulo `M1`. -/
def sb (x y : Nat) : Nat := Nat.add x (Nat.mul N1 y)

def mx2 (y u t : Nat) : Nat := Nat.add y (Nat.land u (Nat.sub t (Nat.shiftRight t 111)))
def mx1 (y u T : Nat) : Nat := mx2 y u (Nat.land u T)
/-- The larger digit at each place, for digits less than `2 ^ 111`. The digits of `T` are `2 ^ 111`. -/
def mx (x y T : Nat) : Nat := mx1 y (Nat.sub (Nat.lor x T) y) T
/-- The larger digits of the upper and the lower half (`b` binary digits). -/
def half (v b T : Nat) : Nat := mx (Nat.shiftRight v b) (Nat.mod v (Nat.pow 2 b)) T
/-- The sum of the upper and the lower half. -/
def hadd (v b : Nat) : Nat := Nat.add (Nat.shiftRight v b) (Nat.mod v (Nat.pow 2 b))
/-- The sum of the outer supports. `D0`, `D1`, `D2` are the coordinates of the eight directions for all corner views. -/
def supp (D0 D1 D2 : Nat) : Nat :=
  hadd (hadd (hadd (half (half (half (Nat.add (Nat.add (Nat.mul D0 K0) (Nat.mul D1 K1)) (Nat.add (Nat.mul D2 K2) Kc)) b128 T128) b64 T64) b32 T32)
    b16) b8) b4
/-- `n₁ C₂ - n₂ C₁`, with positive digits. -/
def crb (n1 C2 n2 C1 : Nat) : Nat := Nat.mod (Nat.add (sb (Nat.mul n1 C2) (Nat.mul n2 C1)) beta32) M1
/-- The sum of a coordinate of the directions times a coordinate of the inner vertices. -/
def wext (D I : Nat) : Nat := Nat.add (Nat.mod (Nat.shiftRight (Nat.mul D I) b28) X4) woff

/-! ## The corners for the rotation -/

/-- The values of the first, second and third coordinate at the eight corners. -/
def lx (x0 x1 : Nat) : Nat := Nat.mul (Nat.add x0 (Nat.mul x1 X4)) (Nat.mul (1 + X8) (1 + R1))
def ly (y0 y1 : Nat) : Nat := Nat.mul (Nat.add y0 (Nat.mul y1 X8)) (Nat.mul (1 + X4) (1 + R1))
def lz (z0 z1 : Nat) : Nat := Nat.mul (Nat.add z0 (Nat.mul z1 R1)) oneab

/-- The products of the coordinates `(t, u)` of the quaternion, from those of the coordinates `(e, x, y, z)` of the chart (`e` is the one that is `S`). -/
def prods1 (c ee ex ey ez xx xy xz yy yz zz : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  match c with
  | 0 => k ee ex ey ez xx xy xz yy yz zz
  | 1 => k xx ex xy xz ee ey ez yy yz zz
  | 2 => k yy xy ey yz xx ex xz ee ez zz
  | .succ (.succ (.succ _)) => k zz xz yz ez xx xy ex yy ey ee

/-- The products `t²`, `t u₀`, `t u₁`, `t u₂`, `u₀²`, `u₀ u₁`, `u₀ u₂`, `u₁²`, `u₁ u₂`, `u₂²` at the corners. The ends of the intervals have their signs here. -/
def prods (c x0 x1 y0 y1 z0 z1 : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  prods1 c (Nat.mul SS one8) (Nat.mul S (lx x0 x1)) (Nat.mul S (ly y0 y1)) (Nat.mul S (lz z0 z1))
    (lx (Nat.mul x0 x0) (Nat.mul x1 x1)) (Nat.mul (Nat.mul (Nat.add x0 (Nat.mul x1 X4)) (Nat.add y0 (Nat.mul y1 X8))) (1 + R1))
    (Nat.mul (Nat.mul (Nat.add x0 (Nat.mul x1 X4)) (Nat.add z0 (Nat.mul z1 R1))) (1 + X8))
    (ly (Nat.mul y0 y0) (Nat.mul y1 y1)) (Nat.mul (Nat.mul (Nat.add y0 (Nat.mul y1 X8)) (Nat.add z0 (Nat.mul z1 R1))) (1 + X4))
    (lz (Nat.mul z0 z0) (Nat.mul z1 z1)) k

/-- `|x - o|`. -/
def dist (x o : Nat) : Nat := Nat.add (Nat.sub x o) (Nat.sub o x)

/-- `t`, `u₀`, `u₁`, `u₂` and `|t|` at the corners. -/
def lins (c x0 x1 y0 y1 z0 z1 : Nat) (k : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  match c with
  | 0 => k (Nat.mul S one8) (lx (Nat.add x0 nS) (Nat.add x1 nS)) (ly (Nat.add y0 nS) (Nat.add y1 nS)) (lz (Nat.add z0 nS) (Nat.add z1 nS)) (Nat.mul S one8)
  | 1 => k (lx (Nat.add x0 nS) (Nat.add x1 nS)) (Nat.mul S one8) (ly (Nat.add y0 nS) (Nat.add y1 nS)) (lz (Nat.add z0 nS) (Nat.add z1 nS)) (lx (dist x0 S) (dist x1 S))
  | 2 => k (ly (Nat.add y0 nS) (Nat.add y1 nS)) (lx (Nat.add x0 nS) (Nat.add x1 nS)) (Nat.mul S one8) (lz (Nat.add z0 nS) (Nat.add z1 nS)) (ly (dist y0 S) (dist y1 S))
  | .succ (.succ (.succ _)) =>
    k (lz (Nat.add z0 nS) (Nat.add z1 nS)) (lx (Nat.add x0 nS) (Nat.add x1 nS)) (ly (Nat.add y0 nS) (Nat.add y1 nS)) (Nat.mul S one8) (lz (dist z0 S) (dist z1 S))

/-! ## The test -/

/-- All 32 digits are at least 0. -/
def nn (x : Nat) : Bool := Nat.beq T32 (Nat.land (Nat.mod (Nat.add x T32) M1) T32)

/-- A quadratic form in `(t, u)`. -/
def quad (tt t0 t1 t2 a00 a01 a02 a11 a12 a22 gt g0 g1 g2 g00 g01 g02 g11 g12 g22 : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul tt gt) (Nat.add (Nat.mul a00 g00) (Nat.add (Nat.mul a11 g11) (Nat.mul a22 g22))))
    (Nat.mul 2 (Nat.add (Nat.add (Nat.mul t0 g0) (Nat.add (Nat.mul t1 g1) (Nat.mul t2 g2))) (Nat.add (Nat.mul a01 g01) (Nat.add (Nat.mul a02 g02) (Nat.mul a12 g12)))))

/-- The form is at least 0 at all corners, together with the contribution `ex` of the multipliers, and the square coefficients of `u` aren't positive. -/
def test3 (c x0 x1 y0 y1 z0 z1 ex gt g0 g1 g2 g00 g01 g02 g11 g12 g22 : Nat) : Bool :=
  prods c x0 x1 y0 y1 z0 z1 (fun tt t0 t1 t2 a00 a01 a02 a11 a12 a22 =>
    nn (Nat.add ex (Nat.mul S2' (quad tt t0 t1 t2 a00 a01 a02 a11 a12 a22 gt g0 g1 g2 g00 g01 g02 g11 g12 g22)))) &&
  nn (Nat.mul N1 (Nat.add g00 (Nat.add (Nat.mul X4 g11) (Nat.mul X8 g22))))

/-- The coefficients of the form. Here `nh` is minus the outer side, and `nu = nh - 1`: the form is lowered by `|u|²`, so it is positive for all poses except the
identity, and some direction isn't 0. -/
def test2 (c x0 x1 y0 y1 z0 z1 ex W00 W11 W22 W01 W10 W02 W20 W12 W21 nh nu : Nat) : Bool :=
  test3 c x0 x1 y0 y1 z0 z1 ex (Nat.add (Nat.add W00 (Nat.add W11 W22)) nh) (sb W21 W12) (sb W02 W20) (sb W10 W01)
    (Nat.add (sb W00 (Nat.add W11 W22)) nu) (Nat.add W01 W10) (Nat.add W02 W20) (Nat.add (sb W11 (Nat.add W00 W22)) nu) (Nat.add W12 W21)
    (Nat.add (sb W22 (Nat.add W00 W11)) nu)

def test1 (c x0 x1 y0 y1 z0 z1 ex D0 D1 D2 nh : Nat) : Bool :=
  test2 c x0 x1 y0 y1 z0 z1 ex (wext D0 I0) (wext D1 I1) (wext D2 I2) (wext D0 I1) (wext D1 I0) (wext D0 I2) (wext D2 I0) (wext D1 I2) (wext D2 I1) nh
    (Nat.add nh (Nat.mul N1 one4))

/-- The leaf for the directions `D0`, `D1`, `D2`. The ends of the intervals have their signs. -/
def leaf2 (c x0 x1 y0 y1 z0 z1 ex D0 D1 D2 : Nat) : Bool := test1 c x0 x1 y0 y1 z0 z1 ex D0 D1 D2 (Nat.mul N1 (Nat.add (supp D0 D1 D2) hoff))

/-! ## Reading the contacts -/

/-- Read the contacts for the vertices in the list. `m` has a binary digit for each vertex. A coordinate has `w` digits, and `no` stands for `-2 ^ (w - 1)`. Each
vector is subtracted at the place `Jl`, so the sum stays 0. -/
def rdc (w no Jl : Nat) (k : Nat → Nat → Nat → Nat → Bool) : List Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, C, C0, C1, C2 => k C C0 C1 C2
  | s :: l, m, C, C0, C1, C2 =>
    match Nat.mod m 2 with
    | 0 => rdc w no Jl k l (Nat.shiftRight m 1) C C0 C1 C2
    | .succ _ => rdc w no Jl k l (Nat.shiftRight m 1) (Nat.shiftRight C (Nat.mul 3 w))
        (Nat.add C0 (Nat.mul (Nat.add (Nat.mod C (Nat.pow 2 w)) no) (sb (L (Nat.mul 4 s)) Jl)))
        (Nat.add C1 (Nat.mul (Nat.add (Nat.mod (Nat.shiftRight C w) (Nat.pow 2 w)) no) (sb (L (Nat.mul 4 s)) Jl)))
        (Nat.add C2 (Nat.mul (Nat.add (Nat.mod (Nat.shiftRight C (Nat.mul 2 w)) (Nat.pow 2 w)) no) (sb (L (Nat.mul 4 s)) Jl)))

/-! ## Multipliers -/

/-- The contribution of the multipliers. `m0`, `m1`, `m2` is the combination of the normals of the mirrors, `av` the sum of the absolute values of their multipliers, `av0` that of `v0`;
`n2` are the squares `2 |n|²`; `al` is about `S² / (√2 |n|)`. (`al x² + S⁴ / al ≥ 2 S² x`.) -/
def ext (n1 n2 nq m0 m1 m2 v0 av0 av al T U0 U1 U2 AT : Nat) : Nat :=
  Nat.add (Nat.mul 536870912 (Nat.add (Nat.mul (Nat.add U0 (Nat.add U1 U2)) (Nat.mul v0 E4))
      (Nat.add (Nat.mul T (Nat.add (Nat.mul m0 E4) (Nat.add (Nat.mul m1 n1) (Nat.mul m2 n2))))
        (Nat.add (Nat.mul U0 (sb (Nat.mul m1 n2) (Nat.mul m2 n1))) (Nat.add (Nat.mul U1 (sb (Nat.mul m2 E4) (Nat.mul m0 n2))) (Nat.mul U2 (sb (Nat.mul m0 n1) (Nat.mul m1 E4))))))))
    (Nat.mul (Nat.mul N1 AT) (Nat.add (Nat.mul (Nat.add (Nat.mul 8796093022208 av0) (Nat.mul (Nat.mul SS av) (Nat.add (Nat.div SS al) 1))) one4) (Nat.mul (Nat.mul av al) nq)))

/-- Digit `i` of `D` in the base `2 ^ b`. -/
def fld (D b i : Nat) : Nat := Nat.mod (Nat.shiftRight D (Nat.mul b i)) (Nat.pow 2 b)

/-- Read the multipliers: `o = 2 ^ (w - 1)`, four numbers with `w` digits, and one with four digits. -/
def mult (n1 n2 nq C w o T U0 U1 U2 AT : Nat) : Nat :=
  ext n1 n2 nq (Nat.add (fld C w 3) (Nat.mul N1 (fld C w 2))) (Nat.add (fld C w 1) (Nat.mul N1 (fld C w 3))) (Nat.add (fld C w 2) (Nat.mul N1 (fld C w 1)))
    (Nat.add (fld C w 0) (Nat.mul N1 o)) (dist (fld C w 0) o) (Nat.add (dist (fld C w 1) o) (Nat.add (dist (fld C w 2) o) (dist (fld C w 3) o)))
    (Nat.add 6656 (Nat.mul 320 (Nat.mod (Nat.shiftRight C (Nat.mul 4 w)) 16))) T U0 U1 U2 AT

/-! ## Leaves -/

/-- `x` for the four corner views, minus `S`. -/
def pack (x0 x1 c0 c1 : Nat) : Nat := Nat.add nE4 (Nat.add (Nat.mul x0 c0) (Nat.mul x1 c1))
/-- `(x - S)²` for the four corner views. -/
def packsq (x0 x1 c0 c1 : Nat) : Nat := Nat.add (Nat.mul (Nat.mul (dist x0 S) (dist x0 S)) c0) (Nat.mul (Nat.mul (dist x1 S) (dist x1 S)) c1)

/-- `p`, `q` and `p² + q²` for the four corner views. If the box meets the diagonal `p = q`, two corners can move to the diagonal, because the domain is `q ≤ p`. -/
def views (p0 p1 q0 q1 : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  match Nat.ble p0 q0 && Nat.ble q1 p1 with
  | true => k (Nat.add (pack q0 q1 1 X2) (Nat.mul p1 p1c)) (pack q0 q1 q0c q1c)
      (Nat.add (Nat.add (packsq q0 q1 1 X2) (packsq p1 S p1c 0)) (packsq q0 q1 q0c q1c))
  | false => match Nat.ble q0 p0 && Nat.ble p1 q1 with
    | true => k (pack p0 p1 p0c p1c) (Nat.add (pack p0 p1 X2 X3) (Nat.mul q0 q0c))
        (Nat.add (packsq p0 p1 p0c p1c) (Nat.add (packsq p0 p1 X2 X3) (packsq q0 S q0c 0)))
    | false => k (pack p0 p1 p0c p1c) (pack q0 q1 q0c q1c) (Nat.add (packsq p0 p1 p0c p1c) (packsq q0 q1 q0c q1c))

/-- The type of tests for a box. -/
abbrev BoxFn := (p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 : Nat) → Bool

/-- The part of a leaf that belongs to the contacts. After the binary digits for the vertices (7) come: the vertex with minus the sum (3), and the number `e = w - 1` (4).
Then the contacts. -/
def leaf (c n1 n2 x0 x1 y0 y1 z0 z1 D ex : Nat) (k : Nat → Bool) : Bool :=
  rdc (Nat.add (Nat.mod (Nat.shiftRight D 10) 16) 1) (Nat.mul N1 (Nat.pow 2 (Nat.mod (Nat.shiftRight D 10) 16))) (L (Nat.mul 4 (Nat.mod (Nat.shiftRight D 7) 8)))
    (fun D' C0 C1 C2 => leaf2 c (Nat.add x0 nS) (Nat.add x1 nS) (Nat.add y0 nS) (Nat.add y1 nS) (Nat.add z0 nS) (Nat.add z1 nS) ex
      (crb n1 C2 n2 C1) (crb n2 C0 E4 C2) (crb E4 C1 n1 C0) && k D')
    [0, 1, 2, 3, 4, 5, 6] D (Nat.shiftRight D 14) 0 0 0

/-- `2 (S² + p² + q²)`. -/
def sqs (R : Nat) : Nat := Nat.mul 2 (Nat.add (Nat.mul SS one4) R)

/-- A leaf without multipliers. -/
def leafA (c D : Nat) (k : Nat → Bool) : BoxFn := fun p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 =>
  views p0 p1 q0 q1 (fun P Q _ => leaf c P Q x0 x1 y0 y1 z0 z1 D 0 k)

/-- A leaf with multipliers: the number `w - 1` (4), then the numbers, then the contacts. -/
def leafB (c D : Nat) (k : Nat → Bool) : BoxFn := fun p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 =>
  views p0 p1 q0 q1 (fun P Q R => lins c x0 x1 y0 y1 z0 z1 (fun T U0 U1 U2 AT =>
    leaf c P Q x0 x1 y0 y1 z0 z1 (Nat.shiftRight D (Nat.add 12 (Nat.mul 4 (Nat.mod D 16))))
      (mult P Q (sqs R) (Nat.shiftRight D 4) (Nat.add (Nat.mod D 16) 1) (Nat.pow 2 (Nat.mod D 16)) T U0 U1 U2 AT) k))

/-! ## The tree -/

def mid (x y : Nat) : Nat := Nat.shiftRight (Nat.add x y) 1

/-- One node. The kinds are: split `p`, `q`, `x`, `y`, `z` in the middle (0 to 4), a leaf without and with multipliers (5, 6), and 7 with one more digit: a box with
`p ≤ q` (0; the upper end of the range of `p` belongs to the next box), or a box that is treated elsewhere (1; the number of the other proof has 12 digits). -/
def node (sp : Nat → BoxFn) (c : Nat) (rec : Nat → (Nat → Bool) → BoxFn)
    (D : Nat) (k : Nat → Bool) (p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 : Nat) : Bool :=
  match Nat.mod D 8 with
  | 0 => rec (Nat.shiftRight D 3) (fun D => rec D k (mid p0 p1) p1 q0 q1 x0 x1 y0 y1 z0 z1) p0 (mid p0 p1) q0 q1 x0 x1 y0 y1 z0 z1
  | 1 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 (mid q0 q1) q1 x0 x1 y0 y1 z0 z1) p0 p1 q0 (mid q0 q1) x0 x1 y0 y1 z0 z1
  | 2 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 q0 q1 (mid x0 x1) x1 y0 y1 z0 z1) p0 p1 q0 q1 x0 (mid x0 x1) y0 y1 z0 z1
  | 3 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 q0 q1 x0 x1 (mid y0 y1) y1 z0 z1) p0 p1 q0 q1 x0 x1 y0 (mid y0 y1) z0 z1
  | 4 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 q0 q1 x0 x1 y0 y1 (mid z0 z1) z1) p0 p1 q0 q1 x0 x1 y0 y1 z0 (mid z0 z1)
  | 5 => leafA c (Nat.shiftRight D 3) k p0 p1 q0 q1 x0 x1 y0 y1 z0 z1
  | 6 => leafB c (Nat.shiftRight D 3) k p0 p1 q0 q1 x0 x1 y0 y1 z0 z1
  | .succ (.succ (.succ (.succ (.succ (.succ (.succ _)))))) =>
    match Nat.mod (Nat.shiftRight D 3) 2 with
    | 0 => (Nat.ble p1 q0 && Nat.ble (Nat.add q0 1) S2') && k (Nat.shiftRight D 4)
    | .succ _ => sp (Nat.mod (Nat.shiftRight D 4) 4096) p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 && k (Nat.shiftRight D 16)

/-- Check a tree of depth less than `fuel`; then continue with the rest of the digits. -/
def run (sp : Nat → BoxFn) (c : Nat) (fuel : Nat) : Nat → (Nat → Bool) → BoxFn :=
  Nat.rec (fun _ _ _ _ _ _ _ _ _ _ _ _ => false) (fun _ rec => node sp c rec) fuel

-- Only for the elaborator, which should not compute these numbers.
attribute [irreducible] L M1 N1 K0 K1 K2 Kc I0 I1 I2 T32 T64 T128 hoff woff beta32 R1 X1 X2 X3 X4 X8

end CompactSeptopert.Kernel

end
