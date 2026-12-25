module

public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The checker

This file has only definitions. `Sound.lean` proves that the test is correct.

**Boxes.** All coordinates are integers over `S = 2 ^ 14`. A box has a face `f` (the coordinate of the vector part `u` that is largest), a kind
and a sign. In coordinates shifted by `f` the pose is

* view: the shift of `(1, p, q)`, where `p + 1` and `q + 1` are in `[p0, p1] / S` and `[q0, q1] / S`;
* quaternion: `t ± s (1, a, b)`, where `a + 1` and `b + 1` are in `[a0, a1] / S` and `[b0, b1] / S`; and
  `t = 1` and `s ∈ [r0, r1] / S` (kind 0), or `s = 1` and `t ∈ [r0, r1] / S` (kind 1).

**Leaves.** A leaf has an integer vector `c_s` for each inner vertex `s` (many are 0; the sum is 0), and multipliers for the inequalities of the cell:
integers `v0` for `±(u₀ + u₁ + u₂) ≤ q₀`, `v1`, `v2`, `v3` for the three mirrors (the signs are those of the inequalities), and `l8, l9 ≥ 0` for `q ≤ p`.
A box outside the cell is a leaf without contacts.

**Certificates.** A tree is a natural number, read from the lowest binary digits: three digits for the kind of the node, then its data, then its
subtrees. The boxes are computed from the root.

**Kernel arithmetic.** The kernel multiplies natural numbers of any size quickly, but each step of a program costs some microseconds. So all numbers of
the same kind for the corners of the box are the digits of one number, in base `2 ^ 112`. A leaf is one computation with these numbers:

* a digit for each corner view (4), times
* each corner of the rectangle for `a`, `b` (4), times
* each end for `r`, and the polar form of the two ends (3), times
* each choice of the penalties for `a` and `b` (4).

The last step tests the leading binary digit of all 192 numbers. Negative numbers are represented modulo a power of 2: `N1` stands for `-1` modulo
`M1`. A number `+ Be16` modulo `M1` has positive digits again.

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
/-- Ones for the corners of the rectangle. -/
def oneab : Nat := (1 + X4) * (1 + X8)
def one16 : Nat := one4 * oneab
def one32 : Nat := one16 * (1 + L 16)
def oneabS : Nat := S * oneab
def oneabS2 : Nat := SS * oneab
def E4 : Nat := S * one4
/-- `-S` in four digits. -/
def nE4 : Nat := N1 * E4
/-- `-S`. -/
def nS : Nat := N1 * S
def p0c : Nat := 1 + X2
def p1c : Nat := X1 * p0c
def q0c : Nat := 1 + X1
def q1c : Nat := X2 * q0c
def a0c : Nat := 1 + X8
def a1c : Nat := X4 * a0c
def b0c : Nat := 1 + X4
def b1c : Nat := X8 * b0c
/-- The bias of a coordinate of a direction, `2 ^ 34`. -/
def beta32 : Nat := 17179869184 * one32
def J (j : Nat) : Nat := L (32 * j)
/-- The vertices plus `(7, 7, 7)`, as a table with four binary digits for each coordinate; vertex `j` begins at the place `12 j`. The last vertex is there twice. -/
def vtab : Nat := 0xeee_eee_a33_3a3_33a_0ee_e0e_ee0
/-- One coordinate of the vertices, for the outer supports. -/
def K0 : Nat := 14 * J 1 + 14 * J 2 + 10 * J 3 + 3 * J 4 + 3 * J 5 + 14 * J 6 + 14 * J 7
def K1 : Nat := 14 * J 0 + 14 * J 2 + 3 * J 3 + 10 * J 4 + 3 * J 5 + 14 * J 6 + 14 * J 7
def K2 : Nat := 14 * J 0 + 14 * J 1 + 3 * J 3 + 3 * J 4 + 10 * J 5 + 14 * J 6 + 14 * J 7
def Kc : Nat := beta32 * (14 * J 0 + 14 * J 1 + 14 * J 2 + 26 * J 3 + 26 * J 4 + 26 * J 5)
/-- One coordinate of the vertices in reverse order, for the inner vertices. -/
def I0 : Nat := 14 * L 24 + 14 * L 20 + 10 * L 16 + 3 * L 12 + 3 * L 8 + 14 * L 4 + 14 * L 0
def I1 : Nat := 14 * L 28 + 14 * L 20 + 3 * L 16 + 10 * L 12 + 3 * L 8 + 14 * L 4 + 14 * L 0
def I2 : Nat := 14 * L 28 + 14 * L 24 + 3 * L 16 + 3 * L 12 + 10 * L 8 + 14 * L 4 + 14 * L 0
def b4 : Nat := 448
def b8 : Nat := 896
def b16 : Nat := 1792
def b28 : Nat := 3136
def b32 : Nat := 3584
def b64 : Nat := 7168
def b128 : Nat := 14336
def T4 : Nat := 2 ^ 111 * one4
def T32 : Nat := 2 ^ 111 * one32
def T64 : Nat := T32 * (1 + L 32)
def T128 : Nat := T64 * (1 + L 64)
/-- `-8 * 42 * 2 ^ 34` and `-72 * 2 ^ 34`: the biases in the sums over the contacts. -/
def hoff : Nat := N1 * (5772436045824 * one4)
def woff : Nat := N1 * (1236950581248 * one4)
def R1 : Nat := L 16
def R2 : Nat := L 32
/-- `S²` for both ends and `2 S²` for the polar form. -/
def TA : Nat := SS * (1 + R1 + 2 * R2)
def Y1 : Nat := L 48
def Y2 : Nat := L 96
def V4 : Nat := 2 * ((1 + Y1) * (1 + Y2))
def y1c : Nat := Y1 * (1 + Y2)
def y2c : Nat := Y2 * (1 + Y1)
/-- The bias of the coefficients, `2 ^ 78`. -/
def Be16 : Nat := 302231454903657293676544 * one16
def TOP16 : Nat := 2 ^ 111 * one16
def ones : Nat := one16 * ((1 + R1 + R2) * ((1 + Y1) * (1 + Y2)))
def TOP : Nat := 2 ^ 111 * ones
def TOP1 : Nat := TOP - ones

/-! ## Outer supports -/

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

/-! ## The forms -/

/-- Positive digits. -/
def bi (x : Nat) : Nat := Nat.mod (Nat.add x Be16) M1

/-- The last step: all values of the form are at least the penalties (for `T = TOP`; and larger for `T = TOP1`). -/
def last (T t2 tr r2 Ut Ur Us P2 P3 wa wb : Nat) : Bool :=
  Nat.beq TOP (Nat.land (Nat.sub
    (Nat.add T (Nat.add (Nat.mul V4 (Nat.add (Nat.mul t2 Ut) (Nat.add (Nat.mul tr Ur) (Nat.mul r2 Us))))
       (Nat.mul r2 (Nat.add (Nat.mul P2 (Nat.mul wa y1c)) (Nat.mul P3 (Nat.mul wb y2c))))))
    (Nat.mul Be16 (Nat.add (Nat.mul V4 (Nat.add t2 (Nat.add tr r2))) (Nat.mul r2 (Nat.add (Nat.mul wa y1c) (Nat.mul wb y2c)))))) TOP)

/-- The coefficients of `t²`, `t r` and `r²`, and the negated square coefficients of `a` and `b`. Here `nh` is minus the outer side, `A`, `B`, `AB`, `AA`, `BB` are
the values of `a`, `b`, … at the corners of the rectangle, and `x2`, `xr`, `y2` are the contributions of the multipliers. -/
def forms (t2 tr r2 sg W00 W11 W22 W01 W10 W02 W20 W12 W21 nh A B AB AA BB wa wb x2 xr y2 : Nat) : Bool :=
  last TOP t2 tr r2
    (bi (Nat.add x2 (Nat.mul 2 (Nat.mul oneabS2 (Nat.add (Nat.add W00 W11) (Nat.add W22 nh))))))
    (bi (Nat.add xr (Nat.mul 2 (Nat.mul (Nat.mul sg S2') (Nat.add (Nat.mul B (sb W10 W01)) (Nat.add (Nat.mul A (sb W02 W20)) (Nat.mul oneabS (sb W21 W12))))))))
    (bi (Nat.add y2 (Nat.mul 2 (Nat.add (Nat.add (Nat.mul oneabS2 (Nat.add (Nat.add W00 nh) (Nat.mul N1 (Nat.add W11 W22))))
         (Nat.add (Nat.mul AA (Nat.add (Nat.add W11 nh) (Nat.mul N1 (Nat.add W00 W22))))
         (Nat.mul BB (Nat.add (Nat.add W22 nh) (Nat.mul N1 (Nat.add W00 W11))))))
      (Nat.mul 2 (Nat.add (Nat.mul S (Nat.add (Nat.mul A (Nat.add W01 W10)) (Nat.mul B (Nat.add W02 W20))))
         (Nat.mul AB (Nat.add W12 W21))))))))
    (bi (Nat.mul oneab (sb (Nat.add W00 W22) (Nat.add W11 nh))))
    (bi (Nat.mul oneab (sb (Nat.add W00 W11) (Nat.add W22 nh)))) wa wb

/-- One of the directions (digits from the place `448 k` of `D`) has a positive coordinate at all corner views. -/
def nonz (D k : Nat) : Bool :=
  Nat.beq T4 (Nat.land (Nat.add (Nat.mod (Nat.shiftRight D (Nat.mul b4 k)) X4) (Nat.mul 2596148429267413814265230984740863 one4)) T4)

def pick (i D0 D1 D2 : Nat) : Nat := match i with | 0 => D0 | 1 => D1 | .succ (.succ _) => D2

/-- The leaf for the directions `D0`, `D1`, `D2`. Here `a0`, …, `b1` have their signs. -/
def leaf2 (t2 tr r2 sg D0 D1 D2 i k a0 a1 b0 b1 wa wb x2 xr y2 : Nat) : Bool :=
  nonz (pick i D0 D1 D2) k &&
  forms t2 tr r2 sg (wext D0 I0) (wext D1 I1) (wext D2 I2) (wext D0 I1) (wext D1 I0) (wext D0 I2) (wext D2 I0) (wext D1 I2) (wext D2 I1)
    (Nat.mul N1 (Nat.add (supp D0 D1 D2) hoff))
    (Nat.add (Nat.mul a0 a0c) (Nat.mul a1 a1c)) (Nat.add (Nat.mul b0 b0c) (Nat.mul b1 b1c))
    (Nat.mul (Nat.add a0 (Nat.mul a1 X4)) (Nat.add b0 (Nat.mul b1 X8)))
    (Nat.add (Nat.mul (Nat.mul a0 a0) a0c) (Nat.mul (Nat.mul a1 a1) a1c)) (Nat.add (Nat.mul (Nat.mul b0 b0) b0c) (Nat.mul (Nat.mul b1 b1) b1c))
    (Nat.mul wa wa) (Nat.mul wb wb) x2 xr y2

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

/-- `|x - o|`. -/
def dist (x o : Nat) : Nat := Nat.add (Nat.sub x o) (Nat.sub o x)

/-- The multiplier part `γ_t`: the coefficient of `t`, for the corner views. `v` is the sum of the absolute values of the multipliers of the mirrors, `n v` and `n v0` are the
negative absolute values; `nn` are the squares `2 |n|²`; `al` is about `S² / (√2 |n|)`. (`(al x + S² / al) / 2 ≥ S √x`.) -/
def gamT (n0 n1 n2 nn m0 m1 m2 nv0 nv al : Nat) : Nat :=
  Nat.mul oneab (Nat.add
    (Nat.mul SS (Nat.add (Nat.mul 2 (Nat.add (Nat.mul nv0 E4) (Nat.add (Nat.mul n0 m0) (Nat.add (Nat.mul n1 m1) (Nat.mul n2 m2)))))
      (Nat.mul (Nat.mul nv (Nat.add (Nat.div SS al) 1)) one4)))
    (Nat.mul (Nat.mul nv al) nn))

/-- The part `γ_s`: the coefficient of `s`. -/
def gamS (sg n0 n1 n2 m0 m1 m2 v0 A B : Nat) : Nat :=
  Nat.mul (Nat.mul sg S2') (Nat.add (Nat.mul (Nat.mul v0 E4) (Nat.add oneabS (Nat.add A B)))
    (Nat.add (Nat.mul oneabS (sb (Nat.mul m1 n2) (Nat.mul m2 n1)))
      (Nat.add (Nat.mul A (sb (Nat.mul m2 n0) (Nat.mul m0 n2))) (Nat.mul B (sb (Nat.mul m0 n1) (Nat.mul m1 n0))))))

/-- What to do with the multiplier parts: `k x2 xr y2`, the additional coefficients of `t²`, `t r`, `r²`. The parts are multiplied by the coordinate that is `1`. -/
def place (kind gt gs c8 c9 : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  match kind with
  | 0 => k (Nat.add gt c9) (Nat.add gs c8) 0
  | .succ _ => k 0 (Nat.add gt c8) (Nat.add gs c9)

/-- `v0`, …, `v3` with their signs. -/
def mult1 (kind sg n0 n1 n2 nn P Q A B v0 v1 v2 v3 nv0 nv l8 l9 al : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  place kind (gamT n0 n1 n2 nn (sb v3 v2) (sb v1 v3) (sb v2 v1) nv0 nv al) (gamS sg n0 n1 n2 (sb v3 v2) (sb v1 v3) (sb v2 v1) v0 A B)
    (Nat.mul oneabS2 (Nat.mul l8 (sb Q P))) (Nat.mul oneabS2 (Nat.mul l9 (sb Q P))) k

/-- Digit `i` of `D` in the base `2 ^ b`. -/
def fld (D b i : Nat) : Nat := Nat.mod (Nat.shiftRight D (Nat.mul b i)) (Nat.pow 2 b)

/-- Read the multipliers: `o = 2 ^ (w - 1)`, six numbers with `w` digits, and one with 13 digits. -/
def mult (kind sg n0 n1 n2 nn P Q A B C w o : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  mult1 kind sg n0 n1 n2 nn P Q A B (Nat.add (fld C w 0) (Nat.mul N1 o)) (Nat.add (fld C w 1) (Nat.mul N1 o)) (Nat.add (fld C w 2) (Nat.mul N1 o))
    (Nat.add (fld C w 3) (Nat.mul N1 o)) (Nat.mul N1 (dist (fld C w 0) o))
    (Nat.mul N1 (Nat.add (dist (fld C w 1) o) (Nat.add (dist (fld C w 2) o) (dist (fld C w 3) o)))) (fld C w 4) (fld C w 5)
    (Nat.add 4096 (Nat.mod (Nat.shiftRight C (Nat.mul 6 w)) 8192)) k

/-! ## Leaves -/

/-- `t r` for the two ends and the polar form, if one of `t`, `r` is `S`. -/
def RT (r0 r1 : Nat) : Nat := Nat.mul S (Nat.add r0 (Nat.add (Nat.mul r1 R1) (Nat.mul (Nat.add r0 r1) R2)))
/-- The squares for the two ends and the polar form. -/
def RS (r0 r1 : Nat) : Nat := Nat.add (Nat.mul r0 r0) (Nat.add (Nat.mul (Nat.mul r1 r1) R1) (Nat.mul (Nat.mul 2 (Nat.mul r0 r1)) R2))

/-- The three numbers for `t²`, `t r`, `r²`. -/
def rays (kind r0 r1 : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  match kind with
  | 0 => k TA (RT r0 r1) (RS r0 r1)
  | .succ _ => k (RS r0 r1) (RT r0 r1) TA

/-- Shift the coordinates by `f`. -/
def shft (f n0 n1 n2 : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  match f with
  | 0 => k n0 n1 n2
  | 1 => k n1 n2 n0
  | .succ (.succ _) => k n2 n0 n1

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

def sgn (neg : Bool) : Nat := match neg with | false => 1 | true => N1

/-- The type of tests for a box. -/
abbrev BoxFn := (p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : Nat) → Bool

/-- The part of a leaf that belongs to the contacts. After the binary digits for the vertices (7) come: the vertex with minus the sum (3), the number `e = w - 1` (4), and the
place of a positive coordinate (2 and 3). Then the contacts. -/
def leaf (kind sg n0 n1 n2 a0 a1 b0 b1 r0 r1 D : Nat) (x2 xr y2 : Nat) (k : Nat → Bool) : Bool :=
  rdc (Nat.add (Nat.mod (Nat.shiftRight D 10) 16) 1) (Nat.mul N1 (Nat.pow 2 (Nat.mod (Nat.shiftRight D 10) 16))) (L (Nat.mul 4 (Nat.mod (Nat.shiftRight D 7) 8)))
    (fun D' C0 C1 C2 => rays kind r0 r1 (fun t2 tr r2 =>
      leaf2 t2 tr r2 sg (crb n1 C2 n2 C1) (crb n2 C0 n0 C2) (crb n0 C1 n1 C0) (Nat.mod (Nat.shiftRight D 14) 4) (Nat.mod (Nat.shiftRight D 16) 8)
        (Nat.add a0 nS) (Nat.add a1 nS) (Nat.add b0 nS) (Nat.add b1 nS) (Nat.sub a1 a0) (Nat.sub b1 b0) x2 xr y2) && k D')
    [0, 1, 2, 3, 4, 5, 6] D (Nat.shiftRight D 19) 0 0 0

/-- The multipliers of a leaf: the number `w - 1` (4), then the numbers. -/
def mults (kind sg n0 n1 n2 nn P Q a0 a1 b0 b1 D : Nat) (k : Nat → Nat → Nat → Nat → Bool) : Bool :=
  mult kind sg n0 n1 n2 nn P Q (Nat.add (Nat.mul (Nat.add a0 nS) a0c) (Nat.mul (Nat.add a1 nS) a1c)) (Nat.add (Nat.mul (Nat.add b0 nS) b0c) (Nat.mul (Nat.add b1 nS) b1c))
    (Nat.shiftRight D 4) (Nat.add (Nat.mod D 16) 1) (Nat.pow 2 (Nat.mod D 16)) (k (Nat.shiftRight D (Nat.add 23 (Nat.mul 6 (Nat.mod D 16)))))

/-- `2 (S² + p² + q²)`. -/
def sqs (R : Nat) : Nat := Nat.mul 2 (Nat.add (Nat.mul SS one4) R)

/-- A leaf without multipliers. -/
def leafA (f kind : Nat) (neg : Bool) (D : Nat) (k : Nat → Bool) (p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : Nat) : Bool :=
  views p0 p1 q0 q1 (fun P Q _ => shft f E4 P Q (fun n0 n1 n2 => leaf kind (sgn neg) n0 n1 n2 a0 a1 b0 b1 r0 r1 D 0 0 0 k))

/-- A leaf with multipliers. -/
def leafB (f kind : Nat) (neg : Bool) (D : Nat) (k : Nat → Bool) (p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : Nat) : Bool :=
  views p0 p1 q0 q1 (fun P Q R => shft f E4 P Q (fun n0 n1 n2 =>
    mults kind (sgn neg) n0 n1 n2 (sqs R) P Q a0 a1 b0 b1 D (fun D' x2 xr y2 => leaf kind (sgn neg) n0 n1 n2 a0 a1 b0 b1 r0 r1 D' x2 xr y2 k)))

/-- A box outside the cell: only multipliers. -/
def leafC (f kind : Nat) (neg : Bool) (D : Nat) (k : Nat → Bool) (p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : Nat) : Bool :=
  views p0 p1 q0 q1 (fun P Q R => shft f E4 P Q (fun n0 n1 n2 =>
    mults kind (sgn neg) n0 n1 n2 (sqs R) P Q a0 a1 b0 b1 D (fun D' x2 xr y2 =>
      rays kind r0 r1 (fun t2 tr r2 => last TOP1 t2 tr r2 (bi x2) (bi xr) (bi y2) Be16 Be16 0 0) && k D')))

/-! ## The tree -/

def mid (x y : Nat) : Nat := Nat.shiftRight (Nat.add x y) 1

/-- One node. The kinds are: split `p`, `q`, `a`, `b`, `r` in the middle (0 to 4), a leaf without and with multipliers (5, 6), and 7 with two more digits: a box outside of the cell (0),
a box with `p ≤ q` (1; the upper end of the range of `p` belongs to the next box), or a box that is treated elsewhere (2; the number of the other proof has 12 digits). -/
def node (sp : Nat → BoxFn) (f kind : Nat) (neg : Bool) (rec : Nat → (Nat → Bool) → BoxFn)
    (D : Nat) (k : Nat → Bool) (p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : Nat) : Bool :=
  match Nat.mod D 8 with
  | 0 => rec (Nat.shiftRight D 3) (fun D => rec D k (mid p0 p1) p1 q0 q1 a0 a1 b0 b1 r0 r1) p0 (mid p0 p1) q0 q1 a0 a1 b0 b1 r0 r1
  | 1 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 (mid q0 q1) q1 a0 a1 b0 b1 r0 r1) p0 p1 q0 (mid q0 q1) a0 a1 b0 b1 r0 r1
  | 2 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 q0 q1 (mid a0 a1) a1 b0 b1 r0 r1) p0 p1 q0 q1 a0 (mid a0 a1) b0 b1 r0 r1
  | 3 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 q0 q1 a0 a1 (mid b0 b1) b1 r0 r1) p0 p1 q0 q1 a0 a1 b0 (mid b0 b1) r0 r1
  | 4 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 q0 q1 a0 a1 b0 b1 (mid r0 r1) r1) p0 p1 q0 q1 a0 a1 b0 b1 r0 (mid r0 r1)
  | 5 => leafA f kind neg (Nat.shiftRight D 3) k p0 p1 q0 q1 a0 a1 b0 b1 r0 r1
  | 6 => leafB f kind neg (Nat.shiftRight D 3) k p0 p1 q0 q1 a0 a1 b0 b1 r0 r1
  | .succ (.succ (.succ (.succ (.succ (.succ (.succ _)))))) =>
    match Nat.mod (Nat.shiftRight D 3) 4 with
    | 0 => leafC f kind neg (Nat.shiftRight D 5) k p0 p1 q0 q1 a0 a1 b0 b1 r0 r1
    | 1 => (Nat.ble p1 q0 && Nat.ble (Nat.add q0 1) S2') && k (Nat.shiftRight D 5)
    | .succ (.succ _) => sp (Nat.mod (Nat.shiftRight D 5) 4096) p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 && k (Nat.shiftRight D 17)

/-- Check a tree of depth less than `fuel`; then continue with the rest of the digits. -/
def run (sp : Nat → BoxFn) (f kind : Nat) (neg : Bool) (fuel : Nat) : Nat → (Nat → Bool) → BoxFn :=
  Nat.rec (fun _ _ _ _ _ _ _ _ _ _ _ _ => false) (fun _ rec => node sp f kind neg rec) fuel

/-- No box is treated elsewhere. -/
def noSp : Nat → BoxFn := fun _ _ _ _ _ _ _ _ _ _ _ => false

-- Only for the elaborator, which should not compute these numbers.
attribute [irreducible] L M1 N1 TOP16 TOP TOP1 ones K0 K1 K2 Kc I0 I1 I2 T4 T32 T64 T128 hoff woff Be16 beta32 R1 R2 Y1 Y2 X1 X2 X3 X4 X8

end CompactSeptopert.Kernel

end
