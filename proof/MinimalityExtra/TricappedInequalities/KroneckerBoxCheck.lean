module

public import MinimalityExtra.KroneckerSign
public import Mathlib.Tactic

/-!
# Strict signs of polynomials in four variables on a dyadic box

The Bernstein coefficients of a polynomial on a box are found as the digits of one large integer: the variable `x i` in the box
`m i / 2 ^ e i ≤ x i < (m i + 1) / 2 ^ e i` is `(m i * v i + (m i + 1) * u i) / 2 ^ e i` with `u i + v i = 1`. The polynomial is made homogeneous in
every pair
`u i, v i`, without expanding it, and then `v i` is replaced by `1` and `u i` by a power of `2 ^ b`.

* `Poly4`: the polynomials. `Poly4.val`: the value at a real point.
* `allPos`: the test for a list of polynomials on a box. The coefficients are nonnegative, and the value is positive at one point of the box
  which is on the lower wall `x i = m i / 2 ^ e i` for every `i` with `m i ≠ 0`. So the polynomial is positive in the box, also on these walls.
* `Tree4.check`, `Tree4.sound`: divisions of the unit cube; at each leaf all polynomials of one of the given lists are positive.
-/

@[expose] public section

namespace KroneckerBoxCheck

open KroneckerSign

/-- The names of the four variables. -/
inductive Ix where
  | a | b | c | d
deriving DecidableEq, Fintype

/-- Four things, one for each variable. -/
structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

/-- The entry with a given name. -/
def Four.get {α : Type} (q : Four α) : Ix → α
  | .a => q.a
  | .b => q.b
  | .c => q.c
  | .d => q.d

/-- Polynomials with integer coefficients in four variables. -/
inductive Poly4 where
  | num (n : ℕ)
  | var (i : Ix)
  | add (s t : Poly4)
  | sub (s t : Poly4)
  | mul (s t : Poly4)

namespace Poly4

instance : Add Poly4 := ⟨add⟩
instance : Sub Poly4 := ⟨sub⟩
instance : Mul Poly4 := ⟨mul⟩

/-- The value at a point. -/
def val (x : Ix → ℝ) : Poly4 → ℝ
  | num n => n
  | var i => x i
  | add s t => s.val x + t.val x
  | sub s t => s.val x - t.val x
  | mul s t => s.val x * t.val x

/-- The larger one of two numbers. -/
def sup (m n : ℕ) : ℕ := bif Nat.ble m n then n else m

theorem sup_eq (m n : ℕ) : sup m n = max m n := by
  unfold sup
  cases h : Nat.ble m n
  · rw [max_eq_left]
    · rfl
    · by_contra hh
      rw [Nat.ble_eq_true_of_le (by omega)] at h
      exact absurd h (by simp)
  · rw [max_eq_right (Nat.le_of_ble_eq_true h)]
    rfl

/-- Bounds for the degrees. -/
def deg : Poly4 → Four ℕ
  | num _ => ⟨0, 0, 0, 0⟩
  | var .a => ⟨1, 0, 0, 0⟩
  | var .b => ⟨0, 1, 0, 0⟩
  | var .c => ⟨0, 0, 1, 0⟩
  | var .d => ⟨0, 0, 0, 1⟩
  | add s t => ⟨sup s.deg.a t.deg.a, sup s.deg.b t.deg.b, sup s.deg.c t.deg.c, sup s.deg.d t.deg.d⟩
  | sub s t => ⟨sup s.deg.a t.deg.a, sup s.deg.b t.deg.b, sup s.deg.c t.deg.c, sup s.deg.d t.deg.d⟩
  | mul s t => ⟨s.deg.a + t.deg.a, s.deg.b + t.deg.b, s.deg.c + t.deg.c, s.deg.d + t.deg.d⟩

/-- The product of the numbers `o i ^ (sup m i - m i)`. -/
def pad (o m n : Four ℕ) : ℕ :=
  o.a ^ (sup m.a n.a - m.a) * o.b ^ (sup m.b n.b - m.b) * (o.c ^ (sup m.c n.c - m.c) * o.d ^ (sup m.d n.d - m.d))

/-- The homogeneous polynomial: `o i` is in the place of `1`, and `x i` in the place of the variable. -/
def ev (o x : Four ℕ) : Poly4 → ℤ
  | num n => .ofNat n
  | var i => .ofNat (x.get i)
  | add s t => Int.add (Int.mul (.ofNat (pad o s.deg t.deg)) (s.ev o x)) (Int.mul (.ofNat (pad o t.deg s.deg)) (t.ev o x))
  | sub s t => Int.sub (Int.mul (.ofNat (pad o s.deg t.deg)) (s.ev o x)) (Int.mul (.ofNat (pad o t.deg s.deg)) (t.ev o x))
  | mul s t => Int.mul (s.ev o x) (t.ev o x)

/-- A bound for the sum of the coefficients. -/
def bound (o x : Four ℕ) : Poly4 → ℕ
  | num n => n
  | var i => x.get i
  | add s t => pad o s.deg t.deg * s.bound o x + pad o t.deg s.deg * t.bound o x
  | sub s t => pad o s.deg t.deg * s.bound o x + pad o t.deg s.deg * t.bound o x
  | mul s t => s.bound o x * t.bound o x

end Poly4

/-- A box: the numbers `m i` and `2 ^ e i`. -/
structure Box where
  m : Four ℕ
  p : Four ℕ

/-- The numbers in the place of `1`, for `v i = 1` and given `u i`. -/
def Box.one (B : Box) (u : Four ℕ) : Four ℕ := ⟨B.p.a * (1 + u.a), B.p.b * (1 + u.b), B.p.c * (1 + u.c), B.p.d * (1 + u.d)⟩

/-- The numbers in the place of the variables. -/
def Box.pt (B : Box) (u : Four ℕ) : Four ℕ :=
  ⟨B.m.a + (B.m.a + 1) * u.a, B.m.b + (B.m.b + 1) * u.b, B.m.c + (B.m.c + 1) * u.c, B.m.d + (B.m.d + 1) * u.d⟩

/-- `1` for `0`, and `0` for other numbers. -/
def isZero : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

/-- The point where the value is tested. -/
def Box.probe (B : Box) : Four ℕ := ⟨isZero B.m.a, isZero B.m.b, isZero B.m.c, isZero B.m.d⟩

/-- The powers of the base. -/
def powers (n : Four ℕ) (b : ℕ) : Four ℕ :=
  ⟨2 ^ b, 2 ^ (b * (n.a + 1)), 2 ^ (b * ((n.a + 1) * (n.b + 1))), 2 ^ (b * ((n.a + 1) * (n.b + 1) * (n.c + 1)))⟩

/-- The number of places. -/
def places (n : Four ℕ) : ℕ := (n.a + 1) * (n.b + 1) * (n.c + 1) * (n.d + 1)

/-- The mask for the highest bits of the digits. -/
def mask (b L : ℕ) : ℕ := 2 ^ (b - 1) * ((2 ^ (b * L) - 1) / (2 ^ b - 1))

/-- The number is positive. -/
def isPos : ℤ → Bool
  | .ofNat n => Nat.ble 1 n
  | .negSucc _ => false

/-- The number is not negative, and its digits are small. -/
def small (b L : ℕ) : ℤ → Bool
  | .ofNat N => Nat.ble (N + 1) (2 ^ (b * L)) && Nat.beq (Nat.land N (mask b L)) 0
  | .negSucc _ => false

/-- The degrees are at most `n`. -/
def degOK (n m : Four ℕ) : Bool := Nat.ble m.a n.a && Nat.ble m.b n.b && Nat.ble m.c n.c && Nat.ble m.d n.d

/-- The test for one polynomial. -/
def onePos (n : Four ℕ) (B : Box) (b : ℕ) (t : Poly4) : Bool :=
  degOK n t.deg && Nat.ble (t.bound (B.one ⟨1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1⟩) + 1) (2 ^ (b - 1)) &&
    isPos (t.ev (B.one B.probe) (B.pt B.probe)) && small b (places n) (t.ev (B.one (powers n b)) (B.pt (powers n b)))

/-- The sum of the bounds. -/
def bounds (B : Box) : List Poly4 → ℕ
  | [] => 1
  | t :: l => t.bound (B.one ⟨1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1⟩) + bounds B l

/-- The test for a list of polynomials, with a given number of bits. -/
def allPosAux (n : Four ℕ) (B : Box) (b : ℕ) : List Poly4 → Bool
  | [] => true
  | t :: l => onePos n B b t && allPosAux n B b l

/-- The test for a list of polynomials. -/
def allPos (n : Four ℕ) (B : Box) (l : List Poly4) : Bool := allPosAux n B (Nat.log2 (bounds B l) + 2) l

/-- Divisions of a box. The number at a leaf says which list is positive. -/
inductive Tree4 where
  | L (k : ℕ)
  | N (s t : Tree4)

/-- The next variable. -/
def Ix.next : Ix → Ix
  | .a => .b
  | .b => .c
  | .c => .d
  | .d => .a

/-- The lower half. -/
def Box.lo (B : Box) : Ix → Box
  | .a => ⟨⟨2 * B.m.a, B.m.b, B.m.c, B.m.d⟩, ⟨2 * B.p.a, B.p.b, B.p.c, B.p.d⟩⟩
  | .b => ⟨⟨B.m.a, 2 * B.m.b, B.m.c, B.m.d⟩, ⟨B.p.a, 2 * B.p.b, B.p.c, B.p.d⟩⟩
  | .c => ⟨⟨B.m.a, B.m.b, 2 * B.m.c, B.m.d⟩, ⟨B.p.a, B.p.b, 2 * B.p.c, B.p.d⟩⟩
  | .d => ⟨⟨B.m.a, B.m.b, B.m.c, 2 * B.m.d⟩, ⟨B.p.a, B.p.b, B.p.c, 2 * B.p.d⟩⟩

/-- The upper half. -/
def Box.hi (B : Box) : Ix → Box
  | .a => ⟨⟨2 * B.m.a + 1, B.m.b, B.m.c, B.m.d⟩, ⟨2 * B.p.a, B.p.b, B.p.c, B.p.d⟩⟩
  | .b => ⟨⟨B.m.a, 2 * B.m.b + 1, B.m.c, B.m.d⟩, ⟨B.p.a, 2 * B.p.b, B.p.c, B.p.d⟩⟩
  | .c => ⟨⟨B.m.a, B.m.b, 2 * B.m.c + 1, B.m.d⟩, ⟨B.p.a, B.p.b, 2 * B.p.c, B.p.d⟩⟩
  | .d => ⟨⟨B.m.a, B.m.b, B.m.c, 2 * B.m.d + 1⟩, ⟨B.p.a, B.p.b, B.p.c, 2 * B.p.d⟩⟩

/-- A list of polynomials with bounds for the degrees. -/
structure Goal where
  n : Four ℕ
  l : List Poly4

/-- The entry of a list. For numbers that are too large it is a list that is never positive. -/
def pick : List Goal → ℕ → Goal
  | [], _ => ⟨⟨0, 0, 0, 0⟩, [.num 0]⟩
  | h :: _, 0 => h
  | _ :: t, k + 1 => pick t k

/-- The test for all leaves. The boxes are divided in the order `a, b, c, d, a, ...`. -/
def Tree4.check (gs : List Goal) : Tree4 → Ix → Box → Bool
  | L k, _, B => allPos (pick gs k).n B (pick gs k).l
  | N s t, i, B => s.check gs i.next (B.lo i) && t.check gs i.next (B.hi i)

/-- The unit cube. -/
def Box.unit : Box := ⟨⟨0, 0, 0, 0⟩, ⟨1, 1, 1, 1⟩⟩

theorem Tree4.check_node {gs : List Goal} {s t : Tree4} {i : Ix} {B : Box} (h : s.check gs i.next (B.lo i) = true) (h' : t.check gs i.next (B.hi i) =
    true) :
    (Tree4.N s t).check gs i B = true := by
  rw [Tree4.check, h, h']; rfl

end KroneckerBoxCheck
