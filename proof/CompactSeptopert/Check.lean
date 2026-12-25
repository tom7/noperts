module

public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The checker

This file has only definitions. `Sound.lean` proves that the test is correct.

**Boxes.** All coordinates are integers over `S = 4096`. A box has a face `f` (the coordinate of the vector part `u` that is largest), a kind
and a sign. In coordinates shifted by `f` the pose is

* view: the shift of `(1, p, q)`, where `p + 1` and `q + 1` are in `[p0, p1] / S` and `[q0, q1] / S`;
* quaternion: `t ± s (1, a, b)`, where `a + 1` and `b + 1` are in `[a0, a1] / S` and `[b0, b1] / S`; and
  `t = 1` and `s ∈ [r0, r1] / S` (kind 0), or `s = 1` and `t ∈ [r0, r1] / S` (kind 1).

**Certificates.** A tree is a natural number, read from the lowest binary digits: three digits for the kind of the node, then its data, then its
subtrees. The boxes are computed from the root.

**Kernel arithmetic.** The kernel multiplies natural numbers of any size quickly, but each step of a program costs some microseconds. So all numbers of
the same kind for the corners of the box are the digits of one number, in base `2 ^ 96`. A leaf is one computation with these numbers:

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

/-- `2 ^ (96 i)`. -/
abbrev L (i : Nat) : Nat := Nat.pow 2 (Nat.mul 96 i)

def S : Nat := 4096
def SS : Nat := 16777216
def X1 : Nat := L 1
def X2 : Nat := L 2
def X3 : Nat := L 3
def X4 : Nat := L 4
def X8 : Nat := L 8
def M1 : Nat := L 16
/-- `-1` modulo `M1`. -/
def N1 : Nat := M1 - 1
def one4 : Nat := 1 + X1 + X2 + X3
def one12 : Nat := one4 * (1 + X4 + X8)
/-- Ones for the corners of the rectangle. -/
def oneab : Nat := (1 + X4) * (1 + X8)
def one16 : Nat := one4 * oneab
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
/-- The three contacts are `c`, `c'` and `-c-c'`. -/
def k1 : Nat := (1 + N1 * X8) % M1
def k2 : Nat := (X4 + N1 * X8) % M1
def beta12 : Nat := 1073741824 * one12
def J (j : Nat) : Nat := L (12 * j)
/-- The vertices plus `(7, 7, 7)`, coordinate by coordinate; the last vertex twice. -/
def K0 : Nat := 14 * J 1 + 14 * J 2 + 10 * J 3 + 3 * J 4 + 3 * J 5 + 14 * J 6 + 14 * J 7
def K1 : Nat := 14 * J 0 + 14 * J 2 + 3 * J 3 + 10 * J 4 + 3 * J 5 + 14 * J 6 + 14 * J 7
def K2 : Nat := 14 * J 0 + 14 * J 1 + 3 * J 3 + 3 * J 4 + 10 * J 5 + 14 * J 6 + 14 * J 7
def Kc : Nat := beta12 * (14 * J 0 + 14 * J 1 + 14 * J 2 + 26 * J 3 + 26 * J 4 + 26 * J 5)
/-- The same as a table with four binary digits for each coordinate and for each vertex a multiple of 12. -/
def vtab : Nat := 0xeee_a33_3a3_33a_0ee_e0e_ee0
def T12 : Nat := 2 ^ 95 * one12
def T24 : Nat := T12 * (1 + L 12)
def T48 : Nat := T24 * (1 + L 24)
def b4 : Nat := 384
def b8 : Nat := 768
def b12 : Nat := 1152
def b24 : Nat := 2304
def b48 : Nat := 4608
def mask4 : Nat := X4
def hoff : Nat := N1 * (135291469824 * one4)
def R1 : Nat := L 16
def R2 : Nat := L 32
/-- `S²` for both ends and `2 S²` for the polar form. -/
def TA : Nat := SS * (1 + R1 + 2 * R2)
def Y1 : Nat := L 48
def Y2 : Nat := L 96
def V4 : Nat := 4 * ((1 + Y1) * (1 + Y2))
def y1c : Nat := Y1 * (1 + Y2)
def y2c : Nat := Y2 * (1 + Y1)
def Be16 : Nat := 9223372036854775808 * one16
def TOP16 : Nat := 2 ^ 95 * one16
def TOP : Nat := TOP16 * ((1 + R1 + R2) * ((1 + Y1) * (1 + Y2)))
def S2' : Nat := 8192

/-! ## Outer supports -/

/-- `x - y` modulo `M1`. -/
def sb (x y : Nat) : Nat := Nat.add x (Nat.mul N1 y)

def mx2 (y u t : Nat) : Nat := Nat.add y (Nat.land u (Nat.sub t (Nat.shiftRight t 95)))
def mx1 (y u T : Nat) : Nat := mx2 y u (Nat.land u T)
/-- The larger digit at each place, for digits less than `2 ^ 95`. The digits of `T` are `2 ^ 95`. -/
def mx (x y T : Nat) : Nat := mx1 y (Nat.sub (Nat.lor x T) y) T
/-- The larger digits of the upper and the lower half (`b` binary digits). -/
def half (v b T : Nat) : Nat := mx (Nat.shiftRight v b) (Nat.mod v (Nat.pow 2 b)) T
/-- The sum over the three contacts. -/
def hsum (h : Nat) : Nat := Nat.mod (Nat.add h (Nat.add (Nat.shiftRight h b4) (Nat.shiftRight h b8))) mask4
/-- `d0`, `d1`, `d2` are the coordinates of the three directions for all corner views. -/
def supp (d0 d1 d2 : Nat) : Nat :=
  hsum (half (half (half (Nat.add (Nat.add (Nat.mul d0 K0) (Nat.mul d1 K1)) (Nat.add (Nat.mul d2 K2) Kc)) b48 T48) b24 T24) b12 T12)
/-- `n₁ C₂ - n₂ C₁`, with positive digits. -/
def crb (n1 C2 n2 C1 : Nat) : Nat := Nat.mod (Nat.add (sb (Nat.mul n1 C2) (Nat.mul n2 C1)) beta12) M1
/-- Minus the sum of the outer supports. -/
def nsupp (n0 n1 n2 C0 C1 C2 : Nat) : Nat := Nat.mul N1 (Nat.add (supp (crb n1 C2 n2 C1) (crb n2 C0 n0 C2) (crb n0 C1 n1 C0)) hoff)

/-! ## The forms -/

/-- Positive digits. -/
def bi (x : Nat) : Nat := Nat.mod (Nat.add x Be16) M1

/-- The last step: all values of the form are at least the penalties. -/
def last (t2 tr r2 Ut Ur Us P2 P3 wa wb : Nat) : Bool :=
  Nat.beq TOP (Nat.land (Nat.sub
    (Nat.add TOP (Nat.add (Nat.mul V4 (Nat.add (Nat.mul t2 Ut) (Nat.add (Nat.mul tr Ur) (Nat.mul r2 Us))))
       (Nat.mul r2 (Nat.add (Nat.mul P2 (Nat.mul wa y1c)) (Nat.mul P3 (Nat.mul wb y2c))))))
    (Nat.mul Be16 (Nat.add (Nat.mul V4 (Nat.add t2 (Nat.add tr r2))) (Nat.mul r2 (Nat.add (Nat.mul wa y1c) (Nat.mul wb y2c)))))) TOP)

/-- The coefficients of `t²`, `t r` and `r²`, and the negated square coefficients of `a` and `b`. Here `nh` is minus the outer side, `A`, `B`, `AB`, `AA`, `BB` are
the values of `a`, `b`, … at the corners of the rectangle. -/
def forms (t2 tr r2 sg W00 W11 W22 W01 W10 W02 W20 W12 W21 nh A B AB AA BB wa wb : Nat) : Bool :=
  last t2 tr r2
    (bi (Nat.mul oneabS2 (Nat.add (Nat.add W00 W11) (Nat.add W22 nh))))
    (bi (Nat.mul (Nat.mul sg S2') (Nat.add (Nat.mul B (sb W10 W01)) (Nat.add (Nat.mul A (sb W02 W20)) (Nat.mul oneabS (sb W21 W12))))))
    (bi (Nat.add (Nat.add (Nat.mul oneabS2 (Nat.add (Nat.add W00 nh) (Nat.mul N1 (Nat.add W11 W22))))
         (Nat.add (Nat.mul AA (Nat.add (Nat.add W11 nh) (Nat.mul N1 (Nat.add W00 W22))))
         (Nat.mul BB (Nat.add (Nat.add W22 nh) (Nat.mul N1 (Nat.add W00 W11))))))
      (Nat.mul 2 (Nat.add (Nat.mul S (Nat.add (Nat.mul A (Nat.add W01 W10)) (Nat.mul B (Nat.add W02 W20))))
         (Nat.mul AB (Nat.add W12 W21))))))
    (bi (Nat.mul oneab (sb (Nat.add W00 W22) (Nat.add W11 nh))))
    (bi (Nat.mul oneab (sb (Nat.add W00 W11) (Nat.add W22 nh)))) wa wb

/-- The matrix `∑ d_k s_kᵀ` is the cross product of the view with the rows of `B = ∑ c_k s_kᵀ`. Here `a0`, …, `b1` have their signs. -/
def mats (t2 tr r2 sg n0 n1 n2 B00 B01 B02 B10 B11 B12 B20 B21 B22 nh a0 a1 b0 b1 wa wb : Nat) : Bool :=
  forms t2 tr r2 sg
    (sb (Nat.mul n1 B20) (Nat.mul n2 B10)) (sb (Nat.mul n2 B01) (Nat.mul n0 B21)) (sb (Nat.mul n0 B12) (Nat.mul n1 B02))
    (sb (Nat.mul n1 B21) (Nat.mul n2 B11)) (sb (Nat.mul n2 B00) (Nat.mul n0 B20))
    (sb (Nat.mul n1 B22) (Nat.mul n2 B12)) (sb (Nat.mul n0 B10) (Nat.mul n1 B00))
    (sb (Nat.mul n2 B02) (Nat.mul n0 B22)) (sb (Nat.mul n0 B11) (Nat.mul n1 B01))
    nh
    (Nat.add (Nat.mul a0 a0c) (Nat.mul a1 a1c)) (Nat.add (Nat.mul b0 b0c) (Nat.mul b1 b1c))
    (Nat.mul (Nat.add a0 (Nat.mul a1 X4)) (Nat.add b0 (Nat.mul b1 X8)))
    (Nat.add (Nat.mul (Nat.mul a0 a0) a0c) (Nat.mul (Nat.mul a1 a1) a1c)) (Nat.add (Nat.mul (Nat.mul b0 b0) b0c) (Nat.mul (Nat.mul b1 b1) b1c))
    (Nat.mul wa wa) (Nat.mul wb wb)

/-- An entry of `B`. -/
def be (c c' x y z : Nat) : Nat := Nat.add (Nat.add (Nat.mul c x) (Nat.mul c' y)) (Nat.mul (Nat.mul N1 (Nat.add c c')) z)
/-- A coordinate of the three contacts. -/
def cp (c c' : Nat) : Nat := Nat.add (Nat.mul c k1) (Nat.mul c' k2)
/-- A coordinate of a vertex. -/
def dig (n : Nat) : Nat := Nat.mod (Nat.shiftRight vtab n) 16

/-- The leaf for the contacts `(c0, c1, c2)`, `(c0', c1', c2')` and minus their sum, with the vertices `i / 12`, `j / 12`, `k / 12`. -/
def leaf2 (t2 tr r2 sg n0 n1 n2 c0 c1 c2 c0' c1' c2' i j k a0 a1 b0 b1 wa wb : Nat) : Bool :=
  mats t2 tr r2 sg n0 n1 n2
    (be c0 c0' (dig i) (dig j) (dig k)) (be c0 c0' (dig (Nat.add i 4)) (dig (Nat.add j 4)) (dig (Nat.add k 4)))
    (be c0 c0' (dig (Nat.add i 8)) (dig (Nat.add j 8)) (dig (Nat.add k 8)))
    (be c1 c1' (dig i) (dig j) (dig k)) (be c1 c1' (dig (Nat.add i 4)) (dig (Nat.add j 4)) (dig (Nat.add k 4)))
    (be c1 c1' (dig (Nat.add i 8)) (dig (Nat.add j 8)) (dig (Nat.add k 8)))
    (be c2 c2' (dig i) (dig j) (dig k)) (be c2 c2' (dig (Nat.add i 4)) (dig (Nat.add j 4)) (dig (Nat.add k 4)))
    (be c2 c2' (dig (Nat.add i 8)) (dig (Nat.add j 8)) (dig (Nat.add k 8)))
    (nsupp n0 n1 n2 (cp c0 c0') (cp c1 c1') (cp c2 c2')) a0 a1 b0 b1 wa wb

/-- `x y' ≠ y x'`, for `x = X - o`, …. -/
def ne2 (o x y x' y' : Nat) : Bool :=
  (Nat.beq (Nat.add (Nat.mul x y') (Nat.mul o (Nat.add y x'))) (Nat.add (Nat.mul y x') (Nat.mul o (Nat.add x y')))).not

/-- The two contacts are not parallel; then the leaf. The coordinates of the contacts are `C - o`. -/
def leaf1 (t2 tr r2 sg n0 n1 n2 o no C0 C1 C2 C0' C1' C2' i j k a0 a1 b0 b1 wa wb : Nat) : Bool :=
  (ne2 o C0 C1 C0' C1' || ne2 o C1 C2 C1' C2' || ne2 o C0 C2 C0' C2') &&
  leaf2 t2 tr r2 sg n0 n1 n2 (Nat.add C0 no) (Nat.add C1 no) (Nat.add C2 no) (Nat.add C0' no) (Nat.add C1' no) (Nat.add C2' no) i j k a0 a1 b0 b1 wa wb

/-- Digit `i` of `D` in the base `2 ^ b`. -/
def fld (D b i : Nat) : Nat := Nat.mod (Nat.shiftRight D (Nat.mul b i)) (Nat.pow 2 b)

/-- Read the leaf: three vertices, `e`, and six numbers with `e + 1` binary digits. -/
def leaf (t2 tr r2 sg n0 n1 n2 a0 a1 b0 b1 D C o e1 : Nat) : Bool :=
  leaf1 t2 tr r2 sg n0 n1 n2 o (Nat.mul N1 o) (fld C e1 0) (fld C e1 1) (fld C e1 2) (fld C e1 3) (fld C e1 4) (fld C e1 5)
    (Nat.mul 12 (fld D 3 0)) (Nat.mul 12 (fld D 3 1)) (Nat.mul 12 (fld D 3 2))
    (Nat.add a0 nS) (Nat.add a1 nS) (Nat.add b0 nS) (Nat.add b1 nS) (Nat.sub a1 a0) (Nat.sub b1 b0)

/-- `t r` for the two ends and the polar form, if one of `t`, `r` is `S`. -/
def RT (r0 r1 : Nat) : Nat := Nat.mul S (Nat.add r0 (Nat.add (Nat.mul r1 R1) (Nat.mul (Nat.add r0 r1) R2)))
/-- The squares for the two ends and the polar form. -/
def RS (r0 r1 : Nat) : Nat := Nat.add (Nat.mul r0 r0) (Nat.add (Nat.mul (Nat.mul r1 r1) R1) (Nat.mul (Nat.mul 2 (Nat.mul r0 r1)) R2))

def leafK (kind sg n0 n1 n2 a0 a1 b0 b1 r0 r1 D C o e1 : Nat) : Bool :=
  match kind with
  | 0 => leaf TA (RT r0 r1) (RS r0 r1) sg n0 n1 n2 a0 a1 b0 b1 D C o e1
  | .succ _ => leaf (RS r0 r1) (RT r0 r1) TA sg n0 n1 n2 a0 a1 b0 b1 D C o e1

/-- Shift the coordinates by `f`. -/
def shft (f n0 n1 n2 : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  match f with
  | 0 => k n0 n1 n2
  | 1 => k n1 n2 n0
  | .succ (.succ _) => k n2 n0 n1

/-- `x` for the four corner views, minus `S`. -/
def pack (x0 x1 c0 c1 : Nat) : Nat := Nat.add nE4 (Nat.add (Nat.mul x0 c0) (Nat.mul x1 c1))

/-- `p` and `q` for the four corner views. If the box meets the diagonal `p = q`, two corners can move to the diagonal, because the domain is `q ≤ p`. -/
def views (p0 p1 q0 q1 : Nat) (k : Nat → Nat → Bool) : Bool :=
  match Nat.ble p0 q0 && Nat.ble q1 p1 with
  | true => k (pack p1 (Nat.add q0 (Nat.mul q1 X2)) p1c 1) (pack q0 q1 q0c q1c)
  | false => match Nat.ble q0 p0 && Nat.ble p1 q1 with
    | true => k (pack p0 p1 p0c p1c) (pack q0 (Nat.add p0 (Nat.mul p1 X1)) q0c X2)
    | false => k (pack p0 p1 p0c p1c) (pack q0 q1 q0c q1c)

def sgn (neg : Bool) : Nat := match neg with | false => 1 | true => N1

/-! ## Boxes outside the domain -/

/-- `|x - S|`. -/
def dist (x : Nat) : Nat := Nat.add (Nat.sub x S) (Nat.sub S x)
def nmax (x y : Nat) : Nat := match Nat.ble x y with | true => y | false => x

/-- `t Z + r Y ≥ 1` at all corners. -/
def pos16 (t r Z Y : Nat) : Bool := Nat.beq TOP16 (Nat.land (Nat.mod (Nat.add (Nat.add (Nat.mul t Z) (Nat.mul r Y)) (Nat.add TOP16 (Nat.mul N1 one16))) M1) TOP16)

/-- `Z` and `Y` are the coefficients of `t` and `r`. -/
def mir1 (kind r0 r1 Z Y : Nat) : Bool :=
  match kind with
  | 0 => pos16 S r0 Z Y && pos16 S r1 Z Y
  | .succ _ => pos16 r0 S Z Y && pos16 r1 S Z Y

/-- The mirror whose normal has a `0` at the place of `n0`; `e0 + …` are the coordinates of the vector part. -/
def mir0 (kind r0 r1 T Y K n0 n1 n2 e0 e12 : Nat) : Bool :=
  mir1 kind r0 r1 (Nat.add (Nat.mul (Nat.mul T oneabS) (sb n1 n2)) (Nat.mul (Nat.mul N1 (Nat.mul K S)) one16))
    (Nat.mul Y (sb (Nat.mul e0 (Nat.add n1 n2)) (Nat.mul e12 n0)))

/-- The view is so short that `K ≥ √2 |n|`. -/
def shortK (P Q K : Nat) : Bool := Nat.ble (Nat.mul 2 (Nat.add SS (Nat.add (Nat.mul P P) (Nat.mul Q Q)))) (Nat.mul K K)

/-- The mirror inequality `i` fails, with the sign `t`. -/
def mirror (kind : Nat) (neg t : Bool) (p0 p1 q0 q1 n0 n1 n2 A B r0 r1 i K : Nat) : Bool :=
  shortK (nmax (dist p0) (dist p1)) (nmax (dist q0) (dist q1)) K &&
  match i with
  | 0 => mir0 kind r0 r1 (sgn t) (Nat.mul (sgn t) (sgn neg)) K n0 n1 n2 oneabS (Nat.add A B)
  | 1 => mir0 kind r0 r1 (sgn t) (Nat.mul (sgn t) (sgn neg)) K n1 n2 n0 A (Nat.add B oneabS)
  | .succ (.succ _) => mir0 kind r0 r1 (sgn t) (Nat.mul (sgn t) (sgn neg)) K n2 n0 n1 B (Nat.add oneabS A)

/-- `s (1 + a + b) > t` at the end `(t, s)`; here `x = a0 + b0`. -/
def sumP (t s x : Nat) : Bool := Nat.ble (Nat.add (Nat.mul S (Nat.add t s)) 1) (Nat.mul s x)
/-- `-s (1 + a + b) > t` at the end `(t, s)`; here `x = a1 + b1`. -/
def sumN (t s x : Nat) : Bool := Nat.ble (Nat.add (Nat.add (Nat.mul S t) (Nat.mul s x)) 1) (Nat.mul S s)
/-- The inequality `|u₀ + u₁ + u₂| ≤ |q₀|` fails. -/
def sumT (kind r0 r1 : Nat) (test : Nat → Nat → Bool) : Bool :=
  match kind with
  | 0 => test S r0 && test S r1
  | .succ _ => test r0 S && test r1 S

/-- The box has no pose in the domain. After the kind of the test (2 digits) come, for a mirror, its number (2), a sign (1), and `K` (14). -/
def prune (f kind : Nat) (neg : Bool) (p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 D : Nat) (k : Nat → Bool) : Bool :=
  match Nat.mod D 4 with
  | 0 => Nat.ble (Nat.add p1 1) q0 && k (Nat.shiftRight D 2)
  | 1 => sumT kind r0 r1 (fun t s => sumP t s (Nat.add a0 b0)) && k (Nat.shiftRight D 2)
  | 2 => sumT kind r0 r1 (fun t s => sumN t s (Nat.add a1 b1)) && k (Nat.shiftRight D 2)
  | .succ (.succ (.succ _)) =>
    shft f E4 (pack p0 p1 p0c p1c) (pack q0 q1 q0c q1c) (fun n0 n1 n2 =>
      mirror kind neg (Nat.beq (Nat.mod (Nat.shiftRight D 4) 2) 1) p0 p1 q0 q1 n0 n1 n2
        (Nat.add (Nat.mul (Nat.add a0 nS) a0c) (Nat.mul (Nat.add a1 nS) a1c)) (Nat.add (Nat.mul (Nat.add b0 nS) b0c) (Nat.mul (Nat.add b1 nS) b1c))
        r0 r1 (Nat.mod (Nat.shiftRight D 2) 4) (Nat.mod (Nat.shiftRight D 5) 16384)) && k (Nat.shiftRight D 19)

/-! ## The tree -/

/-- The type of tests for a box. -/
abbrev BoxFn := (p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : Nat) → Bool

def mid (x y : Nat) : Nat := Nat.shiftRight (Nat.add x y) 1

/-- One node. The kinds are: split `p`, `q`, `a`, `b`, `r` in the middle (0 to 4), a leaf, a box outside of the domain, and a box that is treated elsewhere (its
number has 12 digits). -/
def node (sp : Nat → BoxFn) (f kind : Nat) (neg : Bool) (rec : Nat → (Nat → Bool) → BoxFn)
    (D : Nat) (k : Nat → Bool) (p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : Nat) : Bool :=
  match Nat.mod D 8 with
  | 0 => rec (Nat.shiftRight D 3) (fun D => rec D k (mid p0 p1) p1 q0 q1 a0 a1 b0 b1 r0 r1) p0 (mid p0 p1) q0 q1 a0 a1 b0 b1 r0 r1
  | 1 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 (mid q0 q1) q1 a0 a1 b0 b1 r0 r1) p0 p1 q0 (mid q0 q1) a0 a1 b0 b1 r0 r1
  | 2 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 q0 q1 (mid a0 a1) a1 b0 b1 r0 r1) p0 p1 q0 q1 a0 (mid a0 a1) b0 b1 r0 r1
  | 3 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 q0 q1 a0 a1 (mid b0 b1) b1 r0 r1) p0 p1 q0 q1 a0 a1 b0 (mid b0 b1) r0 r1
  | 4 => rec (Nat.shiftRight D 3) (fun D => rec D k p0 p1 q0 q1 a0 a1 b0 b1 (mid r0 r1) r1) p0 p1 q0 q1 a0 a1 b0 b1 r0 (mid r0 r1)
  | 5 => views p0 p1 q0 q1 (fun P Q => shft f E4 P Q (fun n0 n1 n2 =>
      leafK kind (sgn neg) n0 n1 n2 a0 a1 b0 b1 r0 r1 (Nat.shiftRight D 3) (Nat.shiftRight D 16) (Nat.pow 2 (fld D 4 3))
        (Nat.add (fld D 4 3) 1))) &&
      k (Nat.shiftRight D (Nat.add 22 (Nat.mul 6 (fld D 4 3))))
  | 6 => prune f kind neg p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 (Nat.shiftRight D 3) k
  | .succ (.succ (.succ (.succ (.succ (.succ (.succ _)))))) =>
    sp (Nat.mod (Nat.shiftRight D 3) 4096) p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 && k (Nat.shiftRight D 15)

/-- Check a tree of depth less than `fuel`; then continue with the rest of the digits. -/
def run (sp : Nat → BoxFn) (f kind : Nat) (neg : Bool) (fuel : Nat) : Nat → (Nat → Bool) → BoxFn :=
  Nat.rec (fun _ _ _ _ _ _ _ _ _ _ _ _ => false) (fun _ rec => node sp f kind neg rec) fuel

/-- No box is treated elsewhere. -/
def noSp : Nat → BoxFn := fun _ _ _ _ _ _ _ _ _ _ _ => false

end CompactSeptopert.Kernel

end
