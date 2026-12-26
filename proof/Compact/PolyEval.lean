module

@[expose] public section

/-!
# Polynomials on a box, as large integers: the definitions

This file has only definitions; the kernel evaluates them. `PolyDigits.lean`, `PolyRep.lean` and `PolyBox.lean` have the theorems.

**Boxes.** Coordinate `i` of a point `x` is in `[lo i, hi i] / den i`.

**Bernstein coefficients.** On the box write `den x = (lo + hi y) / (1 + y)` with `y ≥ 0`. A polynomial `F(x)` of degree `d` (in each variable), times `(den (1 + y)) ^ d`, is a
polynomial in `y`; its coefficients are positive multiples of the Bernstein coefficients of `F`. If they are not negative then `F ≥ 0` on the box.

**One value for all of them.** At `y i = 2 ^ (b * stride i)` the coefficients are the digits of the value in the base `2 ^ b`. So a checker evaluates the polynomials at
`lo + hi y` with large integers `y`, adds `2 ^ (b - 1)` to each digit, and tests the leading binary digits. The kernel multiplies large integers quickly.
-/

namespace Compact.Local

/-! ### Exponents and terms -/

/-- Five numbers, one for each of the variables. -/
structure V5 (α : Type) where
  (x0 x1 x2 x3 x4 : α)

/-- Exponents or degrees. -/
abbrev Deg := V5 Nat

/-- The sum, for each variable. -/
def Deg.add (d e : Deg) : Deg :=
  ⟨Nat.add d.x0 e.x0, Nat.add d.x1 e.x1, Nat.add d.x2 e.x2, Nat.add d.x3 e.x3, Nat.add d.x4 e.x4⟩
/-- The difference, for each variable. -/
def Deg.sub (d e : Deg) : Deg :=
  ⟨Nat.sub d.x0 e.x0, Nat.sub d.x1 e.x1, Nat.sub d.x2 e.x2, Nat.sub d.x3 e.x3, Nat.sub d.x4 e.x4⟩
/-- `d` is at most `e` in each variable. -/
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

/-- `v` at the place `i`. -/
def V5.at {α : Type} (v : V5 α) (i : Nat) : α := match i with | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3 | _ => v.x4
/-- Replace the number at the place `i`. -/
def V5.put {α : Type} (v : V5 α) (i : Nat) (a : α) : V5 α :=
  match i with
  | 0 => ⟨a, v.x1, v.x2, v.x3, v.x4⟩ | 1 => ⟨v.x0, a, v.x2, v.x3, v.x4⟩ | 2 => ⟨v.x0, v.x1, a, v.x3, v.x4⟩
  | 3 => ⟨v.x0, v.x1, v.x2, a, v.x4⟩ | _ => ⟨v.x0, v.x1, v.x2, v.x3, a⟩

/-- The degree `k` in variable `i`. -/
def Deg.u (i k : Nat) : Deg := V5.put ⟨0, 0, 0, 0, 0⟩ i k

/-! ### Values -/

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

/-- A sum of terms. -/
def evS (x w : V5 Int) (d : Deg) : List STerm → Int
  | [] => 0
  | t :: l => Int.add (Int.mul t.c (hom x w d t.e)) (evS x w d l)

/-- The dot product. -/
def dot (a0 a1 a2 b0 b1 b2 : Int) : Int := Int.add (Int.add (Int.mul a0 b0) (Int.mul a1 b1)) (Int.mul a2 b2)
/-- A coordinate of a cross product. -/
def crs (a1 a2 b1 b2 : Int) : Int := Int.sub (Int.mul a1 b2) (Int.mul a2 b1)

/-! ### The test of the digits -/

/-- `m` digits `1` in the base `2 ^ b`, times `2 ^ (b - 1)`. -/
def mask (b m : Nat) : Nat :=
  Nat.mul (Nat.pow 2 (Nat.sub b 1)) (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul b m)) 1) (Nat.sub (Nat.pow 2 b) 1))

/-- No digit of `N` is negative. -/
def pos (T : Nat) (N : Int) : Bool :=
  match Int.add N (Int.ofNat T) with
  | .ofNat m => Nat.beq (Nat.land m T) T
  | .negSucc _ => false

/-- The place of the digit for the second variable, if the degree is `d`. -/
def Deg.s1 (d : Deg) : Nat := Nat.succ d.x0
/-- The place for the third variable. -/
def Deg.s2 (d : Deg) : Nat := Nat.mul d.s1 (Nat.succ d.x1)
/-- The place for the fourth variable. -/
def Deg.s3 (d : Deg) : Nat := Nat.mul d.s2 (Nat.succ d.x2)
/-- The place for the fifth variable. -/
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

/-- `w` binary digits, for a number with sign. -/
def num (w D : Nat) : Int := Int.sub (Int.ofNat (Nat.mod D (Nat.pow 2 w))) (Int.ofNat (Nat.pow 2 (Nat.sub w 1)))

/-! ### Bounds and conditions -/

/-- The sum of the absolute values. -/
def sumT : List Term → Nat
  | [] => 0
  | t :: l => Nat.add (Nat.add t.v0.natAbs (Nat.add t.v1.natAbs t.v2.natAbs)) (sumT l)
/-- The sum of the absolute values. -/
def sumS : List STerm → Nat
  | [] => 0
  | t :: l => Nat.add t.c.natAbs (sumS l)

/-- The bound `∏ (2 B_i) ^ d_i` for the box. -/
def mu (B : V5 Nat) (d : Deg) : Nat :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.pow (Nat.mul 2 B.x0) d.x0) (Nat.pow (Nat.mul 2 B.x1) d.x1)) (Nat.pow (Nat.mul 2 B.x2) d.x2))
    (Nat.pow (Nat.mul 2 B.x3) d.x3)) (Nat.pow (Nat.mul 2 B.x4) d.x4)

/-- The number of binary digits for numbers up to `x`, with sign. -/
def width (x : Nat) : Nat := Nat.add (Nat.log2 x) 2

/-- The condition is true for all terms. -/
def allT (p : Term → Bool) : List Term → Bool
  | [] => true
  | t :: l => p t && allT p l
/-- The condition is true for all terms. -/
def allS (p : STerm → Bool) : List STerm → Bool
  | [] => true
  | t :: l => p t && allS p l

/-- `|v i| ≤ B i`. -/
def inB (B : V5 Nat) (v : V5 Int) : Bool :=
  Nat.ble v.x0.natAbs B.x0 && (Nat.ble v.x1.natAbs B.x1 && (Nat.ble v.x2.natAbs B.x2 && (Nat.ble v.x3.natAbs B.x3 && Nat.ble v.x4.natAbs B.x4)))

end Compact.Local

end
