module

public import MinimalityExtra.NearCover
public import MinimalityExtra.ViewCover
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# No fit near the trivial poses: the test with packed integers

The statement is `Good` of `MinimalityExtra.NearCover`. The kernel has fast arithmetic for natural numbers only, and the cost of an
operation hardly depends on the size of the numbers. So integers are residues modulo `2 ^ 7168`, and seven of them are one
number, with digits in base `2 ^ 1024`. The digits 0, 1, 3 belong to the three corners of a triangle of views. Then the digits
0, 1, 2, 3, 4, 6 of a product are the polar coefficients of a quadratic form in the view. The signs of all digits are read off with one
bitwise `and`.

A certificate stores small loads only. At each corner `u` two loads are computed from the others by Cramer's rule, so that
`E = ∑ load • c` is a multiple of `u`. Then `E` itself takes the place of the corner, and no common denominator is needed.
-/

@[expose] public section

namespace MinimalityExtra.NearCover

/-! ### The test -/

/-- The modulus `2 ^ 7168`. -/
def nN : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- `-1` -/
def nm1 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
/-- The base `2 ^ 1024` of the digits. -/
def nX : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def nX3 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- The highest bits of all seven digits. -/
def nOff : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- `nOff`, minus 1 in the digits 0, 1, 2, 3, 4, 6. -/
def nOffP : ℕ := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
/-- `nOff`, minus 1 in the digits 1, 2, 3, 4, 6. -/
def nOffE : ℕ := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def nHalf : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- An integer as a residue. -/
def tc : ℤ → ℕ
  | .ofNat n => n
  | .negSucc n => Nat.mod (Nat.mul nm1 (Nat.succ n)) nN

def sb (x y : ℕ) : ℕ := Nat.add x (Nat.mul nm1 y)

/-- The vector `∑ load • c` and the matrix `∑ load • c Pᵀ`, as residues. -/
structure Kv where
  (x y z a b c d e f g h i : ℕ)

def krA (x y z p q r : ℕ) : Kv :=
  ⟨x, y, z, Nat.mod (Nat.mul x p) nN, Nat.mod (Nat.mul x q) nN, Nat.mod (Nat.mul x r) nN, Nat.mod (Nat.mul y p) nN,
    Nat.mod (Nat.mul y q) nN, Nat.mod (Nat.mul y r) nN, Nat.mod (Nat.mul z p) nN, Nat.mod (Nat.mul z q) nN, Nat.mod (Nat.mul z r) nN⟩
def kr (r : Rw) : Kv := krA (tc r.c.1) (tc r.c.2.1) (tc r.c.2.2) (tc r.P.1) (tc r.P.2.1) (tc r.P.2.2)
def zr : Kv := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- `l r + s` -/
def ax (l : ℕ) (r s : Kv) : Kv :=
  ⟨.add (.mul l r.x) s.x, .add (.mul l r.y) s.y, .add (.mul l r.z) s.z, .add (.mul l r.a) s.a, .add (.mul l r.b) s.b, .add (.mul l r.c) s.c,
    .add (.mul l r.d) s.d, .add (.mul l r.e) s.e, .add (.mul l r.f) s.f, .add (.mul l r.g) s.g, .add (.mul l r.h) s.h, .add (.mul l r.i) s.i⟩
def md (r : Kv) : Kv :=
  ⟨.mod r.x nN, .mod r.y nN, .mod r.z nN, .mod r.a nN, .mod r.b nN, .mod r.c nN, .mod r.d nN, .mod r.e nN, .mod r.f nN, .mod r.g nN,
    .mod r.h nN, .mod r.i nN⟩

def nth (l : List Kv) : ℕ → Kv :=
  List.rec (fun _ => zr) (fun r _ ih n => bif Nat.beq n 0 then r else ih (Nat.sub n 1)) l

/-- Adds the loads that are stored: for each one the number of the row (5 bits) and the load (`w` bits). -/
def fre (rs : List Kv) (w t : ℕ) : ℕ → Kv → Kv :=
  Nat.rec (fun _ s => s) (fun _ ih n s => bif Nat.beq n 0 then s else
    ih (Nat.shiftRight n (Nat.add 5 w)) (ax (Nat.mod (Nat.shiftRight n 5) (Nat.pow 2 w)) (nth rs (Nat.mod n 32)) s)) t

def dt3 (u v w x y z p q r : ℕ) : ℕ :=
  Nat.mod (.add (.add (.mul u (sb (.mul y r) (.mul z q))) (.mul v (sb (.mul z p) (.mul x r)))) (.mul w (sb (.mul x q) (.mul y p)))) nN

def corC (D X Y : ℕ) (r s F : Kv) (k : Kv → Bool) : Bool :=
  Nat.ble D 0x2000000000000000000000 && Nat.ble X 0x1000000000000000000000000000000 && Nat.ble Y 0x1000000000000000000000000000000 &&
    k (md (ax D F (ax X r (ax Y s zr))))
def corB (u v w : ℕ) (r s F : Kv) (k : Kv → Bool) : Bool :=
  corC (dt3 u v w r.x r.y r.z s.x s.y s.z) (dt3 u v w s.x s.y s.z F.x F.y F.z) (dt3 u v w F.x F.y F.z r.x r.y r.z) r s F k
/-- The loads at one corner: `n` is the number of bits `w`, two rows `i`, `j` (5 bits each), and the stored loads. The loads of the
rows `i` and `j` are computed. If `i = j`, all loads are stored. -/
def cor (rs : List Kv) (u v w n : ℕ) (k : Kv → Bool) : Bool :=
  bif Nat.beq (Nat.mod (Nat.shiftRight n 5) 32) (Nat.mod (Nat.shiftRight n 10) 32) then
    k (md (fre rs (Nat.mod n 32) 12 (Nat.shiftRight n 15) zr))
  else corB u v w (nth rs (Nat.mod (Nat.shiftRight n 5) 32)) (nth rs (Nat.mod (Nat.shiftRight n 10) 32))
    (fre rs (Nat.mod n 32) 12 (Nat.shiftRight n 15) zr) k

def eqm (x y : ℕ) : Bool := Nat.beq (Nat.mod x nN) (Nat.mod y nN)
def pos (x : ℕ) : Bool := Nat.ble 1 x && Nat.ble x nHalf
/-- `sg` times the vector is a positive multiple of `u`. -/
def parOk (sg u v w : ℕ) (K : Kv) : Bool :=
  eqm (.mul K.x v) (.mul K.y u) && eqm (.mul K.y w) (.mul K.z v) && eqm (.mul K.z u) (.mul K.x w) &&
    pos (Nat.mod (.mul sg (.add (.add (.mul K.x u) (.mul K.y v)) (.mul K.z w))) nN)

def pk (x y z : ℕ) : ℕ := .add (.add x (.mul nX y)) (.mul nX3 z)
/-- An entry of a matrix `u × N`. -/
def ent (n u m v : ℕ) : ℕ := Nat.mod (sb (.mul n u) (.mul m v)) nN

/-- The digits of `x` plus those of the offset are nonnegative. -/
def sgn (o x : ℕ) : Bool := Nat.beq (Nat.land (Nat.add x o) nOff) nOff
def d3 (x y z p q r : ℕ) : ℕ := .add (.add (.mul x p) (.mul y q)) (.mul z r)

def tstC (o H f₁ f₂ f₃ x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ p₁ q₁ r₁ p₂ q₂ r₂ p₃ q₃ r₃ : ℕ) : Bool :=
  sgn nOff f₁ && sgn nOff f₂ && sgn nOff f₃ &&
  sgn o (.add (.mul H (.add f₁ f₁)) (d3 x₁ y₁ z₁ p₁ q₁ r₁)) && sgn o (.add (.mul H (.add f₂ f₂)) (d3 x₂ y₂ z₂ p₂ q₂ r₂)) &&
  sgn o (.add (.mul H (.add f₃ f₃)) (d3 x₃ y₃ z₃ p₃ q₃ r₃)) && sgn o (.add (.mul H (.add f₁ f₂)) (d3 x₁ y₁ z₁ p₂ q₂ r₂)) &&
  sgn o (.add (.mul H (.add f₁ f₃)) (d3 x₁ y₁ z₁ p₃ q₃ r₃)) && sgn o (.add (.mul H (.add f₂ f₃)) (d3 x₂ y₂ z₂ p₃ q₃ r₃))
/-- `m` is the linear part and `s` the symmetric matrix of the quadratic part. -/
def tstB (o H x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ m₁ m₂ m₃ s₁₁ s₂₂ s₃₃ s₁₂ s₁₃ s₂₃ : ℕ) : Bool :=
  tstC o H (d3 x₁ y₁ z₁ m₁ m₂ m₃) (d3 x₂ y₂ z₂ m₁ m₂ m₃) (d3 x₃ y₃ z₃ m₁ m₂ m₃) x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃
    (d3 x₁ y₁ z₁ s₁₁ s₁₂ s₁₃) (d3 x₁ y₁ z₁ s₁₂ s₂₂ s₂₃) (d3 x₁ y₁ z₁ s₁₃ s₂₃ s₃₃)
    (d3 x₂ y₂ z₂ s₁₁ s₁₂ s₁₃) (d3 x₂ y₂ z₂ s₁₂ s₂₂ s₂₃) (d3 x₂ y₂ z₂ s₁₃ s₂₃ s₃₃)
    (d3 x₃ y₃ z₃ s₁₁ s₁₂ s₁₃) (d3 x₃ y₃ z₃ s₁₂ s₂₂ s₂₃) (d3 x₃ y₃ z₃ s₁₃ s₂₃ s₃₃)
def tstA (o H x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ a b c d e f g h i : ℕ) : Bool :=
  tstB o H x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ (sb h f) (sb c g) (sb d b) (.mul nm1 (.mul 2 (.add e i))) (.mul nm1 (.mul 2 (.add a i)))
    (.mul nm1 (.mul 2 (.add a e))) (.add b d) (.add c g) (.add f h)
/-- The matrices `u × N` for all pairs of corners. -/
def tstM (o H x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ u v w a b c d e f g h i : ℕ) : Bool :=
  tstA o H x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ (ent d w g v) (ent e w h v) (ent f w i v) (ent g u a w) (ent h u b w) (ent i u c w)
    (ent a v d u) (ent b v e u) (ent c v f u)
def tstK (o H sg x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℕ) (A B C : Kv) : Bool :=
  tstM o H x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ (.mul sg (pk A.x B.x C.x)) (.mul sg (pk A.y B.y C.y)) (.mul sg (pk A.z B.z C.z))
    (pk A.a B.a C.a) (pk A.b B.b C.b) (pk A.c B.c C.c) (pk A.d B.d C.d) (pk A.e B.e C.e) (pk A.f B.f C.f)
    (pk A.g B.g C.g) (pk A.h B.h C.h) (pk A.i B.i C.i)

/-- A corner as residues. -/
structure Uv where
  (x y z : ℕ)
def tv (a : V3) : Uv := ⟨tc a.1, tc a.2.1, tc a.2.2⟩
def smV (b : ℕ) (a : V3) : Bool := Nat.ble a.1.natAbs b && Nat.ble a.2.1.natAbs b && Nat.ble a.2.2.natAbs b

/-- A tree of cones of axes: rotate the names of the three edges, bisect an edge, a better bound `H` for the size of `x`, or a
certificate: `f` is the sign of the factor (0 for plus), and the loads at the three corners. In `E` the first corner of the
views is excluded. -/
inductive PT
  | R (t : PT)
  | S (l r : PT)
  | H (g : V3) (d H : ℕ) (t : PT)
  | L (f l₁ l₂ l₃ : ℕ)
  | E (f l₁ l₂ l₃ : ℕ)

inductive QT
  | R (t : QT)
  | S (B G : ℕ) (l r : QT)
  | L (rows : List ℕ) (k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇ : PT)

inductive WT
  | U (z : V3) (l r : WT)
  | T (i j k : ℕ) (a b c : V3) (t : QT)

def lfB (o H sg : ℕ) (rs : List Kv) (a b c x y z : Uv) (l₁ l₂ l₃ : ℕ) : Bool :=
  cor rs a.x a.y a.z l₁ fun A => parOk sg a.x a.y a.z A && cor rs b.x b.y b.z l₂ fun B => parOk sg b.x b.y b.z B &&
    cor rs c.x c.y c.z l₃ fun C => parOk sg c.x c.y c.z C && tstK o H sg x.x x.y x.z y.x y.y y.z z.x z.y z.z A B C
def lf (o H f : ℕ) (rs : List Kv) (a b c : Uv) (w₁ w₂ w₃ : V3) (l₁ l₂ l₃ : ℕ) : Bool :=
  Nat.ble H 0x100000 && smV 0x100000 w₁ && smV 0x100000 w₂ && smV 0x100000 w₃ &&
    lfB o H (bif Nat.beq f 0 then 1 else nm1) rs a b c (tv w₁) (tv w₂) (tv w₃) l₁ l₂ l₃

def pchkK (R : ℕ) (rs : List Kv) (a b c : Uv) (exok : Bool) : PT → ℕ → V3 → V3 → V3 → Bool
  | .R t, H, w₁, w₂, w₃ => pchkK R rs a b c exok t H w₂ w₃ w₁
  | .S l r, H, w₁, w₂, w₃ => pchkK R rs a b c exok l H w₁ w₂ (comb 1 1 w₂ w₃) && pchkK R rs a b c exok r H w₁ (comb 1 1 w₂ w₃) w₃
  | .H g d H t, _, w₁, w₂, w₃ => decide (0 < d) && decide ((d : ℤ) ≤ dot g w₁) && decide ((d : ℤ) ≤ dot g w₂) &&
    decide ((d : ℤ) ≤ dot g w₃) && decide ((H : ℤ) * H * dot g g ≤ d * d * (R * R)) && pchkK R rs a b c exok t H w₁ w₂ w₃
  | .L f l₁ l₂ l₃, H, w₁, w₂, w₃ => lf nOffP H f rs a b c w₁ w₂ w₃ l₁ l₂ l₃
  | .E f l₁ l₂ l₃, H, w₁, w₂, w₃ => exok && lf nOffE H f rs a b c w₁ w₂ w₃ l₁ l₂ l₃

/-- The three corners `u` satisfy `n₁ · u ≥ 0 ≥ n₂ · u`. -/
def rimOk (u v w : ℕ) (r : Rw) : Bool :=
  sgn nOff (d3 (tc r.n₁.1) (tc r.n₁.2.1) (tc r.n₁.2.2) u v w) &&
    sgn nOff (.mul nm1 (d3 (tc r.n₂.1) (tc r.n₂.2.1) (tc r.n₂.2.2) u v w))

def octs (R H : ℕ) (rs : List Kv) (a b c : Uv) (ex : Bool) (k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇ : PT) : Bool :=
  pchkK R rs a b c ex k₀ H (1024, 0, 0) (0, 1024, 0) (0, 0, 1024) &&
  pchkK R rs a b c ex k₁ H (1024, 0, 0) (0, 1024, 0) (0, 0, -1024) &&
  pchkK R rs a b c ex k₂ H (1024, 0, 0) (0, -1024, 0) (0, 0, 1024) &&
  pchkK R rs a b c ex k₃ H (1024, 0, 0) (0, -1024, 0) (0, 0, -1024) &&
  pchkK R rs a b c ex k₄ H (-1024, 0, 0) (0, 1024, 0) (0, 0, 1024) &&
  pchkK R rs a b c ex k₅ H (-1024, 0, 0) (0, 1024, 0) (0, 0, -1024) &&
  pchkK R rs a b c ex k₆ H (-1024, 0, 0) (0, -1024, 0) (0, 0, 1024) &&
  pchkK R rs a b c ex k₇ H (-1024, 0, 0) (0, -1024, 0) (0, 0, -1024)

def rimAll (a b c : Uv) (rs : List Rw) : Bool := rs.all (rimOk (pk a.x b.x c.x) (pk a.y b.y c.y) (pk a.z b.z c.z))

/-- The bound `37837 R / 64` for the octants is `1024 R / √3`. -/
def hO (R : ℕ) : ℕ := Nat.div (Nat.mul 37837 R) 64

def pchkT (D : Dat) : QT → V3 → V3 → V3 → Bool
  | .R t, a, b, c => pchkT D t b c a
  | .S B G l r, a, b, c => decide (0 < B) && decide (0 < G) && fv (comb B G b c) fun m => pchkT D l a b m && pchkT D r a m c
  | .L rows k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇, a, b, c =>
    smV 0x10000000000000000000000000 a && smV 0x10000000000000000000000000 b && smV 0x10000000000000000000000000 c &&
    rimAll (tv a) (tv b) (tv c) (rows.map fun i => D.tab.getD i noRow) &&
    octs D.R (hO D.R) ((rows.map fun i => D.tab.getD i noRow).map kr) (tv a) (tv b) (tv c) (D.pts.contains a) k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇

def pchk (D : Dat) : WT → List V3 → Bool
  | .U z l r, hs => pchk D l (z :: hs) && pchk D r (neg z :: hs)
  | .T i j k a b c t, hs =>
    decide (0 < dot (hs.getD i (0, 0, 0)) a) && decide (dot (hs.getD i (0, 0, 0)) b = 0) && decide (dot (hs.getD i (0, 0, 0)) c = 0) &&
    decide (dot (hs.getD j (0, 0, 0)) a = 0) && decide (0 < dot (hs.getD j (0, 0, 0)) b) && decide (dot (hs.getD j (0, 0, 0)) c = 0) &&
    decide (dot (hs.getD k (0, 0, 0)) a = 0) && decide (dot (hs.getD k (0, 0, 0)) b = 0) && decide (0 < dot (hs.getD k (0, 0, 0)) c) &&
    pchkT D t a b c

/-- The entries of the table are small enough for the digits. -/
def tabOk (D : Dat) : Bool :=
  D.tab.all fun r => smV (2 ^ 30) r.n₁ && smV (2 ^ 30) r.n₂ && smV (2 ^ 30) r.c && smV (2 ^ 410) r.P

/-! ### Residues -/

set_option exponentiation.threshold 2100

theorem packConsts : ((nN : ℕ) : ℤ) = (2 ^ (1023 + 1)) ^ 7 ∧ nm1 + 1 = nN ∧ ((nX : ℕ) : ℤ) = 2 ^ (1023 + 1) ∧ nX3 = nX ^ 3 ∧
    ((nOff : ℕ) : ℤ) = 2 ^ 1023 * (1 + (nX : ℤ) + (nX : ℤ) ^ 2 + (nX : ℤ) ^ 3 + (nX : ℤ) ^ 4 + (nX : ℤ) ^ 5 + (nX : ℤ) ^ 6) ∧
    ((nOffP : ℕ) : ℤ) = nOff - (1 + (nX : ℤ) + (nX : ℤ) ^ 2 + (nX : ℤ) ^ 3 + (nX : ℤ) ^ 4 + (nX : ℤ) ^ 6) ∧
    ((nOffE : ℕ) : ℤ) = nOff - ((nX : ℤ) + (nX : ℤ) ^ 2 + (nX : ℤ) ^ 3 + (nX : ℤ) ^ 4 + (nX : ℤ) ^ 6) ∧
    (∀ m < 7, nOff.testBit ((1023 + 1) * m + 1023) = true) ∧ nN = 2 * nHalf ∧ 2 ^ 2000 < nHalf := by decide +kernel

/-- `x` is a residue of `z`. -/
def Rs (x : ℕ) (z : ℤ) : Prop := (x : ZMod nN) = (z : ZMod nN)

theorem Rs.add {x y : ℕ} {a b : ℤ} (h : Rs x a) (k : Rs y b) : Rs (Nat.add x y) (a + b) := by
  show ((x + y : ℕ) : ZMod nN) = _; push_cast; rw [h, k]
theorem Rs.mul {x y : ℕ} {a b : ℤ} (h : Rs x a) (k : Rs y b) : Rs (Nat.mul x y) (a * b) := by
  show ((x * y : ℕ) : ZMod nN) = _; push_cast; rw [h, k]
theorem Rs.mod {x : ℕ} {a : ℤ} (h : Rs x a) : Rs (Nat.mod x nN) a := by
  show ((x % nN : ℕ) : ZMod nN) = _; rw [ZMod.natCast_mod]; exact h
theorem Rs.nat (n : ℕ) : Rs n n := by simp [Rs]
theorem Rs.nm1 : Rs nm1 (-1) := by
  have : ((NearCover.nm1 + 1 : ℕ) : ZMod nN) = 0 := by rw [packConsts.2.1]; exact ZMod.natCast_self nN
  push_cast at this
  show ((NearCover.nm1 : ℕ) : ZMod nN) = _
  push_cast
  linear_combination this
theorem Rs.sub {x y : ℕ} {a b : ℤ} (h : Rs x a) (k : Rs y b) : Rs (sb x y) (a - b) := by
  have := h.add (Rs.nm1.mul k)
  rwa [show a + -1 * b = a - b by ring] at this
theorem Rs.cong {x : ℕ} {a b : ℤ} (h : Rs x a) (e : a = b) : Rs x b := e ▸ h
theorem Rs.tc : ∀ z : ℤ, Rs (tc z) z
  | .ofNat n => Rs.nat n
  | .negSucc n => (Rs.nm1.mul (Rs.nat (n + 1))).mod.cong (by rw [Int.negSucc_eq]; push_cast; ring)

theorem nN_gt : (2 : ℤ) ^ 2000 * 2 < nN := by
  have := packConsts.2.2.2.2.2.2.2.2
  rw [this.1]; push_cast; exact_mod_cast (by omega : 2 ^ 2000 * 2 < 2 * nHalf)

theorem Rs.eq_of_eqm {x y : ℕ} {a b : ℤ} (h : Rs x a) (k : Rs y b) (e : eqm x y = true) (hb : |a - b| ≤ 2 ^ 2000) : a = b := by
  have e' : x % nN = y % nN := Nat.eq_of_beq_eq_true e
  have : (a : ZMod nN) = b := by rw [← h, ← k, ← ZMod.natCast_mod x, e', ZMod.natCast_mod]
  rw [ZMod.intCast_eq_intCast_iff] at this
  have hd : ((nN : ℕ) : ℤ) ∣ a - b := this.symm.dvd
  by_contra hne
  have := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ((dvd_abs _ _).mpr hd)
  have g := nN_gt
  have g' := abs_nonneg (a - b)
  generalize (2 : ℤ) ^ 2000 = K at *
  generalize ((nN : ℕ) : ℤ) = N at *
  omega

theorem Rs.pos {x : ℕ} {a : ℤ} (h : Rs x a) (e : pos x = true) (hb : |a| ≤ 2 ^ 2000) : 0 < a := by
  simp only [NearCover.pos, Bool.and_eq_true, Nat.ble_eq] at e
  have h' : ((x : ℤ) : ZMod nN) = (a : ZMod nN) := by rw [Int.cast_natCast]; exact h
  rw [ZMod.intCast_eq_intCast_iff] at h'
  obtain ⟨q, hq⟩ := h'.symm.dvd
  have c := packConsts.2.2.2.2.2.2.2.2
  have c1 : ((nN : ℕ) : ℤ) = 2 * (nHalf : ℕ) := by exact_mod_cast c.1
  have c2 : (2 : ℤ) ^ 2000 < (nHalf : ℕ) := by exact_mod_cast c.2
  have e1 : (1 : ℤ) ≤ x := by exact_mod_cast e.1
  have e2 : (x : ℤ) ≤ (nHalf : ℕ) := by exact_mod_cast e.2
  rw [c1] at hq
  generalize (2 : ℤ) ^ 2000 = K at *
  generalize ((nHalf : ℕ) : ℤ) = N at *
  generalize (x : ℤ) = y at *
  by_contra hn
  have := abs_le.mp hb
  -- `y - a = 2 N q` lies strictly between `0` and `2 N`
  have q1 : 0 < q := by
    by_contra hq0
    have : 2 * N * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  have : 2 * N * 1 ≤ 2 * N * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-! ### Digits -/

/-- `x` is a number with the digits `z`. -/
def Dg (x : ℕ) (z : ℕ → ℤ) : Prop := (x : ZMod nN) = ∑ e ∈ Finset.range 7, (z e : ZMod nN) * (nX : ZMod nN) ^ e

theorem Dg.cong {x : ℕ} {a b : ℕ → ℤ} (h : Dg x a) (e : ∀ i, a i = b i) : Dg x b := (funext e : a = b) ▸ h
theorem Dg.add {x y : ℕ} {a b : ℕ → ℤ} (h : Dg x a) (k : Dg y b) : Dg (Nat.add x y) (fun e => a e + b e) := by
  show ((x + y : ℕ) : ZMod nN) = _
  push_cast
  rw [h, k, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem Dg.mul {x y : ℕ} {a : ℤ} {b : ℕ → ℤ} (h : Rs x a) (k : Dg y b) : Dg (Nat.mul x y) (fun e => a * b e) := by
  show ((x * y : ℕ) : ZMod nN) = _
  push_cast
  rw [h, k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem Dg.sub {x y : ℕ} {a b : ℕ → ℤ} (h : Dg x a) (k : Dg y b) : Dg (sb x y) (fun e => a e - b e) := by
  exact Dg.cong (h.add (Dg.mul Rs.nm1 k)) fun e => by ring
theorem Dg.mod {x : ℕ} {a : ℕ → ℤ} (h : Dg x a) : Dg (Nat.mod x nN) a := by
  show ((x % nN : ℕ) : ZMod nN) = _; rw [ZMod.natCast_mod]; exact h
theorem Dg.d3 {x y z p q r : ℕ} {a b c : ℤ} {u v w : ℕ → ℤ} (h₁ : Rs x a) (h₂ : Rs y b) (h₃ : Rs z c) (k₁ : Dg p u) (k₂ : Dg q v)
    (k₃ : Dg r w) : Dg (d3 x y z p q r) (fun e => a * u e + b * v e + c * w e) :=
  ((Dg.mul h₁ k₁).add (Dg.mul h₂ k₂)).add (Dg.mul h₃ k₃)

/-- The signs of the digits. -/
theorem Dg.sgn {x o : ℕ} {z δ : ℕ → ℤ} (h : Dg x z) (ho : ((o : ℕ) : ℤ) = nOff - ∑ e ∈ Finset.range 7, δ e * (nX : ℤ) ^ e)
    (hδ : ∀ e, 0 ≤ δ e ∧ δ e ≤ 1) (hz : ∀ e < 7, |z e| ≤ 2 ^ 1022) (t : sgn o x = true) : ∀ e < 7, δ e ≤ z e := by
  obtain ⟨c1, -, c3, -, c5, -, -, c8, -⟩ := packConsts
  intro m hm
  have hx : (x : ℤ) ≡ ∑ e ∈ Finset.range 7, z e * (nX : ℤ) ^ e [ZMOD nN] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, h]; push_cast; rfl
  have K := ViewCover.digit (s := 1023) (n := 7) (K := x + o) (z := fun e => z e - δ e + 2 ^ 1023) ?_ ?_ ?_ hm
    (ViewCover.testBit_of_land t (c8 m hm))
  · linarith
  · intro e he
    have := (abs_le.mp (hz e he)).1
    have := (hδ e).2
    have : (2 : ℤ) ^ 1023 = 2 * 2 ^ 1022 := by ring
    have : (1 : ℤ) ≤ 2 ^ 1022 := one_le_pow₀ (by norm_num)
    linarith
  · intro e he
    have := (abs_le.mp (hz e he)).2
    have := (hδ e).1
    have : (2 : ℤ) ^ 1023 = 2 * 2 ^ 1022 := by ring
    have : (2 : ℤ) ^ (1023 + 1) = 4 * 2 ^ 1022 := by ring
    have : (1 : ℤ) ≤ 2 ^ 1022 := one_le_pow₀ (by norm_num)
    linarith
  · rw [← c1, ← c3, Nat.cast_add, ho, c5]
    refine (hx.add_right _).trans (ViewCover.modEq_of_eq ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring

theorem Dg.nonneg {x : ℕ} {z : ℕ → ℤ} (h : Dg x z) (hz : ∀ e < 7, |z e| ≤ 2 ^ 1022) (t : NearCover.sgn nOff x = true) : ∀ e < 7, 0 ≤ z e :=
  Dg.sgn (δ := fun _ => 0) h (by simp) (by simp) hz t

/-- Three digits, at 0, 1, 3. -/
def tri (x y z : ℤ) : ℕ → ℤ
  | 0 => x
  | 1 => y
  | 3 => z
  | _ => 0
theorem Dg.pk {x y z : ℕ} {a b c : ℤ} (h₁ : Rs x a) (h₂ : Rs y b) (h₃ : Rs z c) : Dg (pk x y z) (tri a b c) := by
  show ((x + nX * y + nX3 * z : ℕ) : ZMod nN) = _
  rw [packConsts.2.2.2.1]
  push_cast
  rw [h₁, h₂, h₃]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tri]
  push_cast
  ring

/-- The digits of the matrix entries: `f` is bilinear in the corner of the view and the corner of the loads. -/
def six (f : Fin 3 → Fin 3 → ℤ) : ℕ → ℤ
  | 0 => f 0 0
  | 1 => f 0 1 + f 1 0
  | 2 => f 1 1
  | 3 => f 0 2 + f 2 0
  | 4 => f 1 2 + f 2 1
  | 6 => f 2 2
  | _ => 0
theorem Dg.ent {n u m v : ℕ} {a b c a' b' c' p q r p' q' r' : ℤ} (h₁ : Dg n (tri a b c)) (h₂ : Dg u (tri p q r))
    (h₃ : Dg m (tri a' b' c')) (h₄ : Dg v (tri p' q' r')) :
    Dg (ent n u m v) (six fun i j => ![a, b, c] j * ![p, q, r] i - ![a', b', c'] j * ![p', q', r'] i) := by
  refine Dg.mod ?_
  have e := Rs.nm1
  simp only [Rs, Dg] at *
  show ((n * u + nm1 * (m * v) : ℕ) : ZMod nN) = _
  push_cast at *
  rw [h₁, h₂, h₃, h₄, e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tri, six, Matrix.cons_val]
  push_cast
  ring

/-! ### The sums of the loads -/

/-- The matrix and the vector `∑ load • c`. -/
abbrev St := Mt ℤ × V3

structure Rp (K : Kv) (S : St) : Prop where
  x : Rs K.x S.2.1
  y : Rs K.y S.2.2.1
  z : Rs K.z S.2.2.2
  a : Rs K.a S.1.a
  b : Rs K.b S.1.b
  c : Rs K.c S.1.c
  d : Rs K.d S.1.d
  e : Rs K.e S.1.e
  f : Rs K.f S.1.f
  g : Rs K.g S.1.g
  h : Rs K.h S.1.h
  i : Rs K.i S.1.i

structure Bd (B : ℕ) (S : St) : Prop where
  x : |S.2.1| ≤ B * 2 ^ 30
  y : |S.2.2.1| ≤ B * 2 ^ 30
  z : |S.2.2.2| ≤ B * 2 ^ 30
  a : |S.1.a| ≤ B * 2 ^ 440
  b : |S.1.b| ≤ B * 2 ^ 440
  c : |S.1.c| ≤ B * 2 ^ 440
  d : |S.1.d| ≤ B * 2 ^ 440
  e : |S.1.e| ≤ B * 2 ^ 440
  f : |S.1.f| ≤ B * 2 ^ 440
  g : |S.1.g| ≤ B * 2 ^ 440
  h : |S.1.h| ≤ B * 2 ^ 440
  i : |S.1.i| ≤ B * 2 ^ 440

def cV (v : V3) : ℝ × ℝ × ℝ := (v.1, v.2.1, v.2.2)

/-- `S` is a nonnegative combination of the rows `rs`, as far as we need it. -/
def Nb (rs : List Rw) (S : St) : Prop :=
  ∀ u x τ : ℝ × ℝ × ℝ, (∀ r ∈ rs, rowv r.c r.P u x τ ≤ 0) → tot (cM S.1) (cV S.2) u x τ ≤ 0

structure Ok (rs : List Rw) (B : ℕ) (K : Kv) (S : St) : Prop where
  rp : Rp K S
  bd : Bd B S
  nb : Nb rs S

def axS (l : ℤ) (R S : St) : St :=
  (⟨l * R.1.a + S.1.a, l * R.1.b + S.1.b, l * R.1.c + S.1.c, l * R.1.d + S.1.d, l * R.1.e + S.1.e, l * R.1.f + S.1.f,
    l * R.1.g + S.1.g, l * R.1.h + S.1.h, l * R.1.i + S.1.i⟩, (l * R.2.1 + S.2.1, l * R.2.2.1 + S.2.2.1, l * R.2.2.2 + S.2.2.2))

theorem bd_ax {l b B : ℕ} {x y : ℤ} {M : ℤ} (h : |x| ≤ b * M) (k : |y| ≤ B * M) : |(l : ℤ) * x + y| ≤ ((l * b + B : ℕ) : ℤ) * M := by
  have h1 : |(l : ℤ) * x| ≤ l * (b * M) := ViewCover.abs_mul_le (by simp) h
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 k
    _ = _ := by push_cast; ring

theorem tot_axS (l : ℤ) (R S : St) (u x τ : ℝ × ℝ × ℝ) :
    tot (cM (axS l R S).1) (cV (axS l R S).2) u x τ = l * tot (cM R.1) (cV R.2) u x τ + tot (cM S.1) (cV S.2) u x τ := by
  simp only [tot, frm, cM, cV, axS]
  push_cast
  ring

variable {rs : List Rw}

theorem Ok.ax {l b B : ℕ} {R K : Kv} {T S : St} (h : Ok rs b R T) (k : Ok rs B K S) : Ok rs (l * b + B) (ax l R K) (axS l T S) where
  rp := by
    have n := Rs.nat l
    have h := h.rp
    have k := k.rp
    exact ⟨(n.mul h.x).add k.x, (n.mul h.y).add k.y, (n.mul h.z).add k.z, (n.mul h.a).add k.a, (n.mul h.b).add k.b, (n.mul h.c).add k.c,
      (n.mul h.d).add k.d, (n.mul h.e).add k.e, (n.mul h.f).add k.f, (n.mul h.g).add k.g, (n.mul h.h).add k.h, (n.mul h.i).add k.i⟩
  bd := by
    have h := h.bd
    have k := k.bd
    exact ⟨bd_ax h.x k.x, bd_ax h.y k.y, bd_ax h.z k.z, bd_ax h.a k.a, bd_ax h.b k.b, bd_ax h.c k.c,
      bd_ax h.d k.d, bd_ax h.e k.e, bd_ax h.f k.f, bd_ax h.g k.g, bd_ax h.h k.h, bd_ax h.i k.i⟩
  nb := by
    intro u x τ hr
    rw [tot_axS]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by simp) (h.nb u x τ hr)) (k.nb u x τ hr)

theorem Ok.zr : Ok rs 0 zr (⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, (0, 0, 0)) where
  rp := by constructor <;> exact Rs.nat 0
  bd := by constructor <;> simp
  nb := fun u x τ _ => le_of_eq (by simp [tot, frm, cM, cV])

theorem Ok.md {B : ℕ} {K : Kv} {S : St} (h : Ok rs B K S) : Ok rs B (md K) S :=
  ⟨by have h := h.rp; exact ⟨h.x.mod, h.y.mod, h.z.mod, h.a.mod, h.b.mod, h.c.mod, h.d.mod, h.e.mod, h.f.mod, h.g.mod, h.h.mod, h.i.mod⟩,
    h.bd, h.nb⟩

theorem Ok.mono {B B' : ℕ} {K : Kv} {S : St} (h : Ok rs B K S) (hB : B ≤ B') : Ok rs B' K S := by
  have hB : (B : ℤ) ≤ B' := by exact_mod_cast hB
  have m : ∀ {x M : ℤ}, 0 ≤ M → |x| ≤ B * M → |x| ≤ B' * M := fun hM hx => hx.trans (mul_le_mul_of_nonneg_right hB hM)
  have p : (0 : ℤ) ≤ 2 ^ 30 := by positivity
  have q : (0 : ℤ) ≤ 2 ^ 440 := by positivity
  have b := h.bd
  exact ⟨h.rp, ⟨m p b.x, m p b.y, m p b.z, m q b.a, m q b.b, m q b.c, m q b.d, m q b.e, m q b.f, m q b.g, m q b.h, m q b.i⟩, h.nb⟩

/-- The entries of a vector are bounded by `b`. -/
def Sm (b : ℤ) (v : V3) : Prop := |v.1| ≤ b ∧ |v.2.1| ≤ b ∧ |v.2.2| ≤ b
theorem Sm.of {b : ℕ} {v : V3} (h : smV b v = true) : Sm b v := by
  simp only [smV, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [Int.abs_eq_natAbs] <;> exact_mod_cast ‹_›

theorem Ok.kr {r : Rw} (hr : r ∈ rs) (hc : Sm (2 ^ 30) r.c) (hP : Sm (2 ^ 410) r.P) :
    Ok rs 1 (kr r) (⟨r.c.1 * r.P.1, r.c.1 * r.P.2.1, r.c.1 * r.P.2.2, r.c.2.1 * r.P.1, r.c.2.1 * r.P.2.1, r.c.2.1 * r.P.2.2,
      r.c.2.2 * r.P.1, r.c.2.2 * r.P.2.1, r.c.2.2 * r.P.2.2⟩, r.c) where
  rp := by constructor <;> first | exact Rs.tc _ | exact ((Rs.tc _).mul (Rs.tc _)).mod
  bd := by
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨k1, k2, k3⟩ := hP
    have e : ((1 : ℕ) : ℤ) * 2 ^ 440 = 2 ^ 30 * 2 ^ 410 := by norm_num
    constructor <;> first | (rw [e]; exact ViewCover.abs_mul_le ‹_› ‹_›) | (rwa [Nat.cast_one, one_mul])
  nb := fun u x τ h => le_of_eq_of_le (by simp only [tot, frm, cM, cV, rowv]; push_cast; ring) (h r hr)

/-- The rows of the leaf are small. -/
def Sml (rs : List Rw) : Prop := ∀ r ∈ rs, Sm (2 ^ 30) r.c ∧ Sm (2 ^ 410) r.P

theorem nth_ok (hs : Sml rs) (n : ℕ) : ∃ T, Ok rs 1 (nth (rs.map kr) n) T := by
  suffices h : ∀ (l : List Rw), (∀ r ∈ l, r ∈ rs) → ∀ n, ∃ T, Ok rs 1 (nth (l.map kr) n) T from h rs (fun _ h => h) n
  intro l
  induction l with
  | nil => exact fun _ n => ⟨_, Ok.zr.mono (Nat.zero_le 1)⟩
  | cons r t ih =>
    intro h n
    show ∃ T, Ok rs 1 (bif Nat.beq n 0 then kr r else nth (t.map kr) (n - 1)) T
    cases Nat.beq n 0 with
    | true => exact ⟨_, Ok.kr (h r List.mem_cons_self) (hs r (h r List.mem_cons_self)).1 (hs r (h r List.mem_cons_self)).2⟩
    | false => exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) _

theorem fre_ok (hs : Sml rs) {w : ℕ} (hw : w < 32) : ∀ (t n B : ℕ) (K : Kv), (∃ S, Ok rs B K S) →
    ∃ S, Ok rs (B + t * 2 ^ 31) (fre (rs.map kr) w t n K) S
  | 0, n, B, K, h => by simpa [fre] using h
  | t + 1, n, B, K, h => by
    show ∃ S, Ok rs _ (bif Nat.beq n 0 then K else fre (rs.map kr) w t (Nat.shiftRight n (Nat.add 5 w))
      (ax (Nat.mod (Nat.shiftRight n 5) (Nat.pow 2 w)) (nth (rs.map kr) (Nat.mod n 32)) K)) S
    cases Nat.beq n 0 with
    | true => obtain ⟨S, h⟩ := h; exact ⟨S, h.mono (Nat.le_add_right _ _)⟩
    | false =>
      obtain ⟨S, h⟩ := h
      obtain ⟨T, hT⟩ := nth_ok hs (Nat.mod n 32)
      have hl : Nat.mod (Nat.shiftRight n 5) (Nat.pow 2 w) ≤ 2 ^ 31 :=
        (Nat.mod_lt _ (by positivity : 0 < 2 ^ w)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hB : Nat.mod (Nat.shiftRight n 5) (Nat.pow 2 w) * 1 + B ≤ B + 2 ^ 31 := by omega
      obtain ⟨S', h'⟩ := fre_ok hs hw t (Nat.shiftRight n (Nat.add 5 w)) (B + 2 ^ 31) _ ⟨_, (hT.ax h).mono hB⟩
      exact ⟨S', h'.mono (by ring_nf; omega)⟩

theorem cor_ok (hs : Sml rs) {u v w n : ℕ} {k : Kv → Bool} (h : cor (rs.map kr) u v w n k = true) :
    ∃ K S, Ok rs (2 ^ 122) K S ∧ k K = true := by
  obtain ⟨F, hF⟩ := fre_ok hs (Nat.mod_lt n (by norm_num : 0 < 32)) 12 (Nat.shiftRight n 15) 0 zr ⟨_, Ok.zr⟩
  unfold cor at h
  change (bif _ then k (md (fre (rs.map kr) (n % 32) 12 _ zr)) else corB u v w _ _ (fre (rs.map kr) (n % 32) 12 _ zr) k) = true at h
  cases e : Nat.beq (Nat.mod (Nat.shiftRight n 5) 32) (Nat.mod (Nat.shiftRight n 10) 32) with
  | true => rw [e] at h; exact ⟨_, _, hF.md.mono (by norm_num), h⟩
  | false =>
    rw [e] at h
    obtain ⟨T, hT⟩ := nth_ok hs (Nat.mod (Nat.shiftRight n 5) 32)
    obtain ⟨T', hT'⟩ := nth_ok hs (Nat.mod (Nat.shiftRight n 10) 32)
    simp only [Bool.cond_false, corB, corC, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨_, _, (hF.ax (hT.ax (hT'.ax Ok.zr))).md.mono ?_, h4⟩
    refine (Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.add_le_add (Nat.mul_le_mul_right _ h2)
      (Nat.add_le_add (Nat.mul_le_mul_right _ h3) le_rfl))).trans (by norm_num)

/-! ### The corners -/

/-- `σ` times the vector of `S` is a positive multiple of `a`. -/
def Par (σ : ℤ) (a : V3) (S : St) : Prop :=
  crs' S.2 a ∧ 0 < σ * dot S.2 a
where crs' (x y : V3) : Prop := x.1 * y.2.1 = x.2.1 * y.1 ∧ x.2.1 * y.2.2 = x.2.2 * y.2.1 ∧ x.2.2 * y.1 = x.1 * y.2.2

theorem big {x y : ℤ} (hx : |x| ≤ ((2 ^ 122 : ℕ) : ℤ) * 2 ^ 30) (hy : |y| ≤ 2 ^ 100) : |x * y| ≤ 2 ^ 252 :=
  (ViewCover.abs_mul_le hx hy).trans (by norm_num)

theorem par_of {σ : ℤ} {sg : ℕ} (hσ : Rs sg σ) (hσ' : |σ| ≤ 1) {a : V3} (ha : Sm (2 ^ 100) a) {K : Kv} {S : St}
    (h : Ok rs (2 ^ 122) K S) (e : parOk sg (tc a.1) (tc a.2.1) (tc a.2.2) K = true) : Par σ a S := by
  simp only [parOk, Bool.and_eq_true] at e
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
  obtain ⟨a1, a2, a3⟩ := ha
  have k := h.rp
  have b := h.bd
  have s : ∀ {x y : ℤ}, |x| ≤ 2 ^ 252 → |y| ≤ 2 ^ 252 → |x - y| ≤ 2 ^ 2000 := by
    intro x y hx hy
    refine (abs_sub _ _).trans ((add_le_add hx hy).trans ?_)
    norm_num
  refine ⟨⟨(k.x.mul (Rs.tc _)).eq_of_eqm (k.y.mul (Rs.tc _)) e1 (s (big b.x a2) (big b.y a1)),
    (k.y.mul (Rs.tc _)).eq_of_eqm (k.z.mul (Rs.tc _)) e2 (s (big b.y a3) (big b.z a2)),
    (k.z.mul (Rs.tc _)).eq_of_eqm (k.x.mul (Rs.tc _)) e3 (s (big b.z a1) (big b.x a3))⟩, ?_⟩
  refine (hσ.mul (((k.x.mul (Rs.tc _)).add (k.y.mul (Rs.tc _))).add (k.z.mul (Rs.tc _)))).mod.pos e4 ?_
  refine (ViewCover.abs_mul_le hσ' ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (big b.x a1) (big b.y a2)))
    (big b.z a3)))).trans ?_
  norm_num

/-- The vector `σ S.2`. -/
def sV (σ : ℤ) (S : St) : V3 := (σ * S.2.1, σ * S.2.2.1, σ * S.2.2.2)

theorem par_scale {σ : ℤ} {a : V3} {S : St} (h : Par σ a S) : ∃ s : ℝ, 0 < s ∧ ∀ p : ℝ, p * a.1 = p / s * (sV σ S).1 ∧
    p * a.2.1 = p / s * (sV σ S).2.1 ∧ p * a.2.2 = p / s * (sV σ S).2.2 := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have h1 : (S.2.1 : ℝ) * a.2.1 = S.2.2.1 * a.1 := by exact_mod_cast h1
  have h2 : (S.2.2.1 : ℝ) * a.2.2 = S.2.2.2 * a.2.1 := by exact_mod_cast h2
  have h3 : (S.2.2.2 : ℝ) * a.1 = S.2.1 * a.2.2 := by exact_mod_cast h3
  have h4 : (0 : ℝ) < σ * (S.2.1 * a.1 + S.2.2.1 * a.2.1 + S.2.2.2 * a.2.2) := by simp only [dot] at h4; exact_mod_cast h4
  have hq : (0 : ℝ) < (a.1 : ℝ) ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 := by
    rcases (by positivity : (0 : ℝ) ≤ (a.1 : ℝ) ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2).eq_or_lt with h0 | h0
    · have x1 : (a.1 : ℝ) = 0 := by nlinarith only [h0, sq_nonneg (a.2.1 : ℝ), sq_nonneg (a.2.2 : ℝ)]
      have x2 : (a.2.1 : ℝ) = 0 := by nlinarith only [h0, sq_nonneg (a.1 : ℝ), sq_nonneg (a.2.2 : ℝ)]
      have x3 : (a.2.2 : ℝ) = 0 := by nlinarith only [h0, sq_nonneg (a.1 : ℝ), sq_nonneg (a.2.1 : ℝ)]
      rw [x1, x2, x3] at h4; simp at h4
    · exact h0
  refine ⟨_, div_pos h4 hq, fun p => ?_⟩
  generalize ht : (σ : ℝ) * (S.2.1 * a.1 + S.2.2.1 * a.2.1 + S.2.2.2 * a.2.2) = t at h4
  have t0 := h4.ne'
  have q0 := hq.ne'
  simp only [sV]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> rw [← ht]
  · linear_combination (p * σ * a.2.2) * h3 - (p * σ * a.2.1) * h1
  · linear_combination (p * σ * a.1) * h1 - (p * σ * a.2.2) * h2
  · linear_combination (p * σ * a.2.1) * h2 - (p * σ * a.1) * h3

/-! ### The forms -/

theorem frm_nonneg {H : ℕ} {w₁ w₂ w₃ : V3} {M : Mt ℤ} (h₁ : 0 ≤ lin M w₁) (h₂ : 0 ≤ lin M w₂) (h₃ : 0 ≤ lin M w₃)
    (t₁₁ : 0 ≤ H * (lin M w₁ + lin M w₁) + quad M w₁ w₁) (t₂₂ : 0 ≤ H * (lin M w₂ + lin M w₂) + quad M w₂ w₂)
    (t₃₃ : 0 ≤ H * (lin M w₃ + lin M w₃) + quad M w₃ w₃) (t₁₂ : 0 ≤ H * (lin M w₁ + lin M w₂) + quad M w₁ w₂)
    (t₁₃ : 0 ≤ H * (lin M w₁ + lin M w₃) + quad M w₁ w₃) (t₂₃ : 0 ≤ H * (lin M w₂ + lin M w₃) + quad M w₂ w₃)
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hH : H * (p + q + r) ≤ 1) : 0 ≤ frm (cM M) (pt w₁ w₂ w₃ p q r) := by
  have e : 2 * frm (cM M) (pt w₁ w₂ w₃ p q r) = 2 * (p * ((lin M w₁ : ℤ) : ℝ) + q * (lin M w₂ : ℤ) + r * (lin M w₃ : ℤ)) +
      (p ^ 2 * (quad M w₁ w₁ : ℤ) + q ^ 2 * (quad M w₂ w₂ : ℤ) + r ^ 2 * (quad M w₃ w₃ : ℤ) +
        2 * (p * q * (quad M w₁ w₂ : ℤ) + p * r * (quad M w₁ w₃ : ℤ) + q * r * (quad M w₂ w₃ : ℤ))) := by
    simp only [frm, cM, pt, lin, quad, dot]
    push_cast
    ring
  generalize lin M w₁ = f₁ at *
  generalize lin M w₂ = f₂ at *
  generalize lin M w₃ = f₃ at *
  generalize quad M w₁ w₁ = a at *
  generalize quad M w₂ w₂ = b at *
  generalize quad M w₃ w₃ = c at *
  generalize quad M w₁ w₂ = d at *
  generalize quad M w₁ w₃ = g at *
  generalize quad M w₂ w₃ = k at *
  have h₁ : (0 : ℝ) ≤ f₁ := by exact_mod_cast h₁
  have h₂ : (0 : ℝ) ≤ f₂ := by exact_mod_cast h₂
  have h₃ : (0 : ℝ) ≤ f₃ := by exact_mod_cast h₃
  have t₁₁ : (0 : ℝ) ≤ H * (f₁ + f₁) + a := by exact_mod_cast t₁₁
  have t₂₂ : (0 : ℝ) ≤ H * (f₂ + f₂) + b := by exact_mod_cast t₂₂
  have t₃₃ : (0 : ℝ) ≤ H * (f₃ + f₃) + c := by exact_mod_cast t₃₃
  have t₁₂ : (0 : ℝ) ≤ H * (f₁ + f₂) + d := by exact_mod_cast t₁₂
  have t₁₃ : (0 : ℝ) ≤ H * (f₁ + f₃) + g := by exact_mod_cast t₁₃
  have t₂₃ : (0 : ℝ) ≤ H * (f₂ + f₃) + k := by exact_mod_cast t₂₃
  have hF : 0 ≤ p * f₁ + q * f₂ + r * f₃ := by positivity
  have h := mul_le_mul_of_nonneg_right hH hF
  have a1 := mul_nonneg (sq_nonneg p) t₁₁
  have a2 := mul_nonneg (sq_nonneg q) t₂₂
  have a3 := mul_nonneg (sq_nonneg r) t₃₃
  have a4 := mul_nonneg (mul_nonneg hp hq) t₁₂
  have a5 := mul_nonneg (mul_nonneg hp hr) t₁₃
  have a6 := mul_nonneg (mul_nonneg hq hr) t₂₃
  linarith only [e, h, a1, a2, a3, a4, a5, a6]

/-- What the test proves for one matrix: `δ = 1` means positive, `δ = 0` means nonnegative. -/
def Tst (δ : ℤ) (H : ℕ) (w₁ w₂ w₃ : V3) (M : Mt ℤ) : Prop :=
  (0 ≤ lin M w₁ ∧ 0 ≤ lin M w₂ ∧ 0 ≤ lin M w₃) ∧ δ ≤ H * (lin M w₁ + lin M w₁) + quad M w₁ w₁ ∧
    δ ≤ H * (lin M w₂ + lin M w₂) + quad M w₂ w₂ ∧ δ ≤ H * (lin M w₃ + lin M w₃) + quad M w₃ w₃ ∧
    δ ≤ H * (lin M w₁ + lin M w₂) + quad M w₁ w₂ ∧ δ ≤ H * (lin M w₁ + lin M w₃) + quad M w₁ w₃ ∧
    δ ≤ H * (lin M w₂ + lin M w₃) + quad M w₂ w₃

theorem Tst.tst {H : ℕ} {w₁ w₂ w₃ : V3} {M : Mt ℤ} (h : Tst 1 H w₁ w₂ w₃ M) : tst H w₁ w₂ w₃ M = true := by
  obtain ⟨⟨h1, h2, h3⟩, t1, t2, t3, t4, t5, t6⟩ := h
  simp only [NearCover.tst, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩

/-- The entries of a matrix are bounded by `t`. -/
structure MB (t : ℤ) (M : Mt ℤ) : Prop where
  a : |M.a| ≤ t
  b : |M.b| ≤ t
  c : |M.c| ≤ t
  d : |M.d| ≤ t
  e : |M.e| ≤ t
  f : |M.f| ≤ t
  g : |M.g| ≤ t
  h : |M.h| ≤ t
  i : |M.i| ≤ t

theorem a2 {x y a b : ℤ} (h : |x| ≤ a) (k : |y| ≤ b) : |x + y| ≤ a + b := (abs_add_le _ _).trans (add_le_add h k)
theorem s2 {x y a b : ℤ} (h : |x| ≤ a) (k : |y| ≤ b) : |x - y| ≤ a + b := (abs_sub _ _).trans (add_le_add h k)

theorem lin_bound {M : Mt ℤ} {w : V3} (h : MB (2 ^ 720) M) (hw : Sm (2 ^ 20) w) : |lin M w| ≤ 2 ^ 743 := by
  obtain ⟨w1, w2, w3⟩ := hw
  refine (a2 (a2 (ViewCover.abs_mul_le w1 (s2 h.h h.f)) (ViewCover.abs_mul_le w2 (s2 h.c h.g))) (ViewCover.abs_mul_le w3 (s2 h.d h.b))).trans ?_
  norm_num

/-- The symmetric matrix of the quadratic part. -/
theorem quad_eq (M : Mt ℤ) (v w : V3) : quad M v w =
    w.1 * (v.1 * (-1 * (2 * (M.e + M.i))) + v.2.1 * (M.b + M.d) + v.2.2 * (M.c + M.g)) +
    w.2.1 * (v.1 * (M.b + M.d) + v.2.1 * (-1 * (2 * (M.a + M.i))) + v.2.2 * (M.f + M.h)) +
    w.2.2 * (v.1 * (M.c + M.g) + v.2.1 * (M.f + M.h) + v.2.2 * (-1 * (2 * (M.a + M.e)))) := by
  simp only [quad, dot]; ring

theorem quad_bound {M : Mt ℤ} {v w : V3} (h : MB (2 ^ 720) M) (hv : Sm (2 ^ 20) v) (hw : Sm (2 ^ 20) w) : |quad M v w| ≤ 2 ^ 766 := by
  obtain ⟨w1, w2, w3⟩ := hw
  obtain ⟨v1, v2, v3⟩ := hv
  have m : ∀ {x y : ℤ}, |x| ≤ 2 ^ 720 → |y| ≤ 2 ^ 720 → |x + y| ≤ 2 ^ 722 := fun hx hy => (a2 hx hy).trans (by norm_num)
  have n : ∀ {x y : ℤ}, |x| ≤ 2 ^ 720 → |y| ≤ 2 ^ 720 → |-1 * (2 * (x + y))| ≤ 2 ^ 722 := fun hx hy => by
    rw [abs_mul, abs_mul]; norm_num; exact (mul_le_mul_of_nonneg_left (a2 hx hy) (by norm_num)).trans (by norm_num)
  have t : ∀ {x y z : ℤ}, |x| ≤ 2 ^ 722 → |y| ≤ 2 ^ 722 → |z| ≤ 2 ^ 722 → |v.1 * x + v.2.1 * y + v.2.2 * z| ≤ 2 ^ 744 := fun hx hy hz =>
    (a2 (a2 (ViewCover.abs_mul_le v1 hx) (ViewCover.abs_mul_le v2 hy)) (ViewCover.abs_mul_le v3 hz)).trans (by norm_num)
  rw [quad_eq]
  refine (a2 (a2 (ViewCover.abs_mul_le w1 (t (n h.e h.i) (m h.b h.d) (m h.c h.g))) (ViewCover.abs_mul_le w2 (t (m h.b h.d) (n h.a h.i) (m h.f h.h))))
    (ViewCover.abs_mul_le w3 (t (m h.c h.g) (m h.f h.h) (n h.a h.e)))).trans ?_
  norm_num

theorem test_bound {M : Mt ℤ} {H : ℕ} {v w : V3} (hH : H ≤ 2 ^ 20) (h : MB (2 ^ 720) M) (hv : Sm (2 ^ 20) v) (hw : Sm (2 ^ 20) w) :
    |H * (lin M v + lin M w) + quad M v w| ≤ 2 ^ 1022 := by
  have hH' : |(H : ℤ)| ≤ 2 ^ 20 := by rw [Nat.abs_cast]; exact_mod_cast hH
  refine (a2 (ViewCover.abs_mul_le hH' (a2 (lin_bound h hv) (lin_bound h hw))) (quad_bound h hv hw)).trans ?_
  norm_num

theorem tstA_ok {o H : ℕ} {δ : ℕ → ℤ} (ho : ((o : ℕ) : ℤ) = nOff - ∑ e ∈ Finset.range 7, δ e * (nX : ℤ) ^ e)
    (hδ : ∀ e, 0 ≤ δ e ∧ δ e ≤ 1) (hH : H ≤ 2 ^ 20) {x y z : V3} (hx : Sm (2 ^ 20) x) (hy : Sm (2 ^ 20) y) (hz : Sm (2 ^ 20) z)
    {M : ℕ → Mt ℤ} (hM : ∀ e, MB (2 ^ 720) (M e)) {a b c d e f g h i : ℕ} (ha : Dg a fun e => (M e).a) (hb : Dg b fun e => (M e).b)
    (hc : Dg c fun e => (M e).c) (hd : Dg d fun e => (M e).d) (he : Dg e fun e => (M e).e) (hf : Dg f fun e => (M e).f)
    (hg : Dg g fun e => (M e).g) (hh : Dg h fun e => (M e).h) (hi : Dg i fun e => (M e).i)
    (t : tstA o H (tc x.1) (tc x.2.1) (tc x.2.2) (tc y.1) (tc y.2.1) (tc y.2.2) (tc z.1) (tc z.2.1) (tc z.2.2) a b c d e f g h i = true) :
    ∀ e < 7, Tst (δ e) H x y z (M e) := by
  have two : Rs 2 2 := Rs.nat 2
  have nH := Rs.nat H
  have m₁ := hh.sub hf
  have m₂ := hc.sub hg
  have m₃ := hd.sub hb
  have s₁₁ := Dg.mul Rs.nm1 (Dg.mul two (he.add hi))
  have s₂₂ := Dg.mul Rs.nm1 (Dg.mul two (ha.add hi))
  have s₃₃ := Dg.mul Rs.nm1 (Dg.mul two (ha.add he))
  have s₁₂ := hb.add hd
  have s₁₃ := hc.add hg
  have s₂₃ := hf.add hh
  have L : ∀ w : V3, Dg (d3 (tc w.1) (tc w.2.1) (tc w.2.2) (sb h f) (sb c g) (sb d b)) fun e => lin (M e) w := fun w =>
    Dg.d3 (Rs.tc _) (Rs.tc _) (Rs.tc _) m₁ m₂ m₃
  have Q : ∀ v w : V3, Dg (.add (.mul H (.add (d3 (tc v.1) (tc v.2.1) (tc v.2.2) (sb h f) (sb c g) (sb d b))
      (d3 (tc w.1) (tc w.2.1) (tc w.2.2) (sb h f) (sb c g) (sb d b))))
      (d3 (tc v.1) (tc v.2.1) (tc v.2.2)
        (d3 (tc w.1) (tc w.2.1) (tc w.2.2) (.mul nm1 (.mul 2 (.add e i))) (.add b d) (.add c g))
        (d3 (tc w.1) (tc w.2.1) (tc w.2.2) (.add b d) (.mul nm1 (.mul 2 (.add a i))) (.add f h))
        (d3 (tc w.1) (tc w.2.1) (tc w.2.2) (.add c g) (.add f h) (.mul nm1 (.mul 2 (.add a e))))))
      fun e => H * (lin (M e) v + lin (M e) w) + quad (M e) v w := fun v w => by
    refine ((Dg.mul nH ((L v).add (L w))).add (Dg.d3 (Rs.tc _) (Rs.tc _) (Rs.tc _)
      (Dg.d3 (Rs.tc _) (Rs.tc _) (Rs.tc _) s₁₁ s₁₂ s₁₃) (Dg.d3 (Rs.tc _) (Rs.tc _) (Rs.tc _) s₁₂ s₂₂ s₂₃)
      (Dg.d3 (Rs.tc _) (Rs.tc _) (Rs.tc _) s₁₃ s₂₃ s₃₃))).cong fun e => ?_
    simp only [quad, dot]
    ring
  have bL : ∀ {w : V3}, Sm (2 ^ 20) w → ∀ e < 7, |lin (M e) w| ≤ 2 ^ 1022 := fun hw e _ =>
    (lin_bound (hM e) hw).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have bQ : ∀ {v w : V3}, Sm (2 ^ 20) v → Sm (2 ^ 20) w → ∀ e < 7, |H * (lin (M e) v + lin (M e) w) + quad (M e) v w| ≤ 2 ^ 1022 :=
    fun hv hw e _ => test_bound hH (hM e) hv hw
  simp only [tstA, tstB, tstC, Bool.and_eq_true] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩ := t
  intro e he
  exact ⟨⟨(L x).nonneg (bL hx) t1 e he, (L y).nonneg (bL hy) t2 e he, (L z).nonneg (bL hz) t3 e he⟩,
    (Q x x).sgn ho hδ (bQ hx hx) t4 e he, (Q y y).sgn ho hδ (bQ hy hy) t5 e he, (Q z z).sgn ho hδ (bQ hz hz) t6 e he,
    (Q x y).sgn ho hδ (bQ hx hy) t7 e he, (Q x z).sgn ho hδ (bQ hx hz) t8 e he, (Q y z).sgn ho hδ (bQ hy hz) t9 e he⟩

/-- The matrices for the six pairs of corners. -/
def Ms (a b c : V3) (A B C : Mt ℤ) : ℕ → Mt ℤ
  | 0 => cx a A
  | 1 => add (cx a B) (cx b A)
  | 2 => cx b B
  | 3 => add (cx a C) (cx c A)
  | 4 => add (cx b C) (cx c B)
  | 6 => cx c C
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem cx_bound {σ : ℤ} (hσ : |σ| ≤ 1) {S T : St} (hS : Bd (2 ^ 122) S) (hT : Bd (2 ^ 122) T) : MB (2 ^ 715) (cx (sV σ S) T.1) := by
  have v : ∀ {x : ℤ}, |x| ≤ ((2 ^ 122 : ℕ) : ℤ) * 2 ^ 30 → |σ * x| ≤ 2 ^ 152 := fun hx => (ViewCover.abs_mul_le hσ hx).trans (by norm_num)
  have m : ∀ {x y z w : ℤ}, |x| ≤ ((2 ^ 122 : ℕ) : ℤ) * 2 ^ 440 → |y| ≤ 2 ^ 152 → |z| ≤ ((2 ^ 122 : ℕ) : ℤ) * 2 ^ 440 → |w| ≤ 2 ^ 152 →
      |x * y - z * w| ≤ 2 ^ 715 := fun hx hy hz hw =>
    (s2 (ViewCover.abs_mul_le hx hy) (ViewCover.abs_mul_le hz hw)).trans (by norm_num)
  have x := v hS.x
  have y := v hS.y
  have z := v hS.z
  exact ⟨m hT.d z hT.g y, m hT.e z hT.h y, m hT.f z hT.i y, m hT.g x hT.a z, m hT.h x hT.b z, m hT.i x hT.c z,
    m hT.a y hT.d x, m hT.b y hT.e x, m hT.c y hT.f x⟩

theorem MB.mono {b b' : ℤ} {M : Mt ℤ} (h : MB b M) (hb : b ≤ b') : MB b' M :=
  ⟨h.a.trans hb, h.b.trans hb, h.c.trans hb, h.d.trans hb, h.e.trans hb, h.f.trans hb, h.g.trans hb, h.h.trans hb, h.i.trans hb⟩
theorem MB.add {M N : Mt ℤ} (h : MB (2 ^ 715) M) (k : MB (2 ^ 715) N) : MB (2 ^ 720) (add M N) := by
  have : (2 : ℤ) ^ 715 + 2 ^ 715 ≤ 2 ^ 720 := by norm_num
  exact ⟨(a2 h.a k.a).trans this, (a2 h.b k.b).trans this, (a2 h.c k.c).trans this, (a2 h.d k.d).trans this, (a2 h.e k.e).trans this,
    (a2 h.f k.f).trans this, (a2 h.g k.g).trans this, (a2 h.h k.h).trans this, (a2 h.i k.i).trans this⟩

theorem Ms_bound {σ : ℤ} (hσ : |σ| ≤ 1) {A B C : St} (hA : Bd (2 ^ 122) A) (hB : Bd (2 ^ 122) B) (hC : Bd (2 ^ 122) C) (e : ℕ) :
    MB (2 ^ 720) (Ms (sV σ A) (sV σ B) (sV σ C) A.1 B.1 C.1 e) := by
  have l : (2 : ℤ) ^ 715 ≤ 2 ^ 720 := by norm_num
  unfold Ms
  split
  · exact (cx_bound hσ hA hA).mono l
  · exact (cx_bound hσ hA hB).add (cx_bound hσ hB hA)
  · exact (cx_bound hσ hB hB).mono l
  · exact (cx_bound hσ hA hC).add (cx_bound hσ hC hA)
  · exact (cx_bound hσ hB hC).add (cx_bound hσ hC hB)
  · exact (cx_bound hσ hC hC).mono l
  · constructor <;> simp

theorem tstK_ok {o H sg : ℕ} {σ : ℤ} (hs : Rs sg σ) (hσ : |σ| ≤ 1) {δ : ℕ → ℤ}
    (ho : ((o : ℕ) : ℤ) = nOff - ∑ e ∈ Finset.range 7, δ e * (nX : ℤ) ^ e)
    (hδ : ∀ e, 0 ≤ δ e ∧ δ e ≤ 1) (hH : H ≤ 2 ^ 20) {x y z : V3} (hx : Sm (2 ^ 20) x) (hy : Sm (2 ^ 20) y) (hz : Sm (2 ^ 20) z)
    {A B C : Kv} {A' B' C' : St} (hA : Ok rs (2 ^ 122) A A') (hB : Ok rs (2 ^ 122) B B') (hC : Ok rs (2 ^ 122) C C')
    (t : tstK o H sg (tc x.1) (tc x.2.1) (tc x.2.2) (tc y.1) (tc y.2.1) (tc y.2.2) (tc z.1) (tc z.2.1) (tc z.2.2) A B C = true) :
    ∀ e < 7, Tst (δ e) H x y z (Ms (sV σ A') (sV σ B') (sV σ C') A'.1 B'.1 C'.1 e) := by
  have a := hA.rp
  have b := hB.rp
  have c := hC.rp
  have sc : ∀ {n : ℕ} {p q r : ℤ}, Dg n (tri p q r) → Dg (Nat.mul sg n) (tri (σ * p) (σ * q) (σ * r)) := fun h =>
    (Dg.mul hs h).cong fun i => by unfold tri; split <;> simp
  have u := sc (Dg.pk a.x b.x c.x)
  have v := sc (Dg.pk a.y b.y c.y)
  have w := sc (Dg.pk a.z b.z c.z)
  refine tstA_ok ho hδ hH hx hy hz (Ms_bound hσ hA.bd hB.bd hC.bd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · exact (Dg.ent (Dg.pk a.d b.d c.d) w (Dg.pk a.g b.g c.g) v).cong fun i => by unfold six Ms; split <;> simp [cx, add, sV]
  · exact (Dg.ent (Dg.pk a.e b.e c.e) w (Dg.pk a.h b.h c.h) v).cong fun i => by unfold six Ms; split <;> simp [cx, add, sV]
  · exact (Dg.ent (Dg.pk a.f b.f c.f) w (Dg.pk a.i b.i c.i) v).cong fun i => by unfold six Ms; split <;> simp [cx, add, sV]
  · exact (Dg.ent (Dg.pk a.g b.g c.g) u (Dg.pk a.a b.a c.a) w).cong fun i => by unfold six Ms; split <;> simp [cx, add, sV]
  · exact (Dg.ent (Dg.pk a.h b.h c.h) u (Dg.pk a.b b.b c.b) w).cong fun i => by unfold six Ms; split <;> simp [cx, add, sV]
  · exact (Dg.ent (Dg.pk a.i b.i c.i) u (Dg.pk a.c b.c c.c) w).cong fun i => by unfold six Ms; split <;> simp [cx, add, sV]
  · exact (Dg.ent (Dg.pk a.a b.a c.a) v (Dg.pk a.d b.d c.d) u).cong fun i => by unfold six Ms; split <;> simp [cx, add, sV]
  · exact (Dg.ent (Dg.pk a.b b.b c.b) v (Dg.pk a.e b.e c.e) u).cong fun i => by unfold six Ms; split <;> simp [cx, add, sV]
  · exact (Dg.ent (Dg.pk a.c b.c c.c) v (Dg.pk a.f b.f c.f) u).cong fun i => by unfold six Ms; split <;> simp [cx, add, sV]

/-! ### A leaf -/

theorem tot_cmb (A B C : St) (p q r : ℝ) (u x τ : ℝ × ℝ × ℝ) : tot (cmb p q r A.1 B.1 C.1) (pt A.2 B.2 C.2 p q r) u x τ =
    p * tot (cM A.1) (cV A.2) u x τ + q * tot (cM B.1) (cV B.2) u x τ + r * tot (cM C.1) (cV C.2) u x τ := by
  simp only [tot, frm, cmb, pt, cM, cV]; ring

/-- The certificate excludes all `x` in the cone. `ex` says that the first corner of the views is excluded. -/
theorem cone_of_lf {o H f : ℕ} {δ : ℕ → ℤ} (ho : ((o : ℕ) : ℤ) = nOff - ∑ e ∈ Finset.range 7, δ e * (nX : ℤ) ^ e)
    (hδ : ∀ e, 0 ≤ δ e ∧ δ e ≤ 1) (hδ' : ∀ e ∈ [1, 2, 3, 4, 6], δ e = 1) (hs : Sml rs) {a b c w₁ w₂ w₃ : V3} {l₁ l₂ l₃ : ℕ}
    (ha : Sm (2 ^ 100) a) (hb : Sm (2 ^ 100) b) (hc : Sm (2 ^ 100) c)
    (h : lf o H f (rs.map kr) (tv a) (tv b) (tv c) w₁ w₂ w₃ l₁ l₂ l₃ = true) {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpq : 0 < p + q + r) (h0 : δ 0 = 1 ∨ 0 < q + r) {p' q' r' : ℝ} (h1 : 0 ≤ p') (h2 : 0 ≤ q') (h3 : 0 ≤ r') (h4 : 0 < p' + q' + r')
    (sz : H * (p' + q' + r') ≤ 1) (τ : ℝ × ℝ × ℝ) : ¬ ∀ s ∈ rs, rowv s.c s.P (pt a b c p q r) (pt w₁ w₂ w₃ p' q' r') τ ≤ 0 := by
  intro hrow
  simp only [lf, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hH, x1⟩, x2⟩, x3⟩, h⟩ := h
  obtain ⟨σ, hs', hσ, hσ2⟩ : ∃ σ : ℤ, Rs (bif Nat.beq f 0 then 1 else nm1) σ ∧ |σ| ≤ 1 ∧ σ * σ = 1 := by
    cases Nat.beq f 0
    · exact ⟨-1, Rs.nm1, by simp, by simp⟩
    · exact ⟨1, Rs.nat 1, by simp, by simp⟩
  generalize (bif Nat.beq f 0 then 1 else nm1) = sg at h hs'
  unfold lfB at h
  obtain ⟨K₁, A, hA, h⟩ := cor_ok hs h
  rw [Bool.and_eq_true] at h
  obtain ⟨e₁, h⟩ := h
  obtain ⟨K₂, B, hB, h⟩ := cor_ok hs h
  rw [Bool.and_eq_true] at h
  obtain ⟨e₂, h⟩ := h
  obtain ⟨K₃, C, hC, h⟩ := cor_ok hs h
  rw [Bool.and_eq_true] at h
  obtain ⟨e₃, h⟩ := h
  have T := tstK_ok hs' hσ ho hδ (hH.trans (by norm_num)) (Sm.of x1) (Sm.of x2) (Sm.of x3) hA hB hC h
  obtain ⟨s, s0, hs1⟩ := par_scale (par_of hs' hσ ha hA e₁)
  obtain ⟨t, t0, ht1⟩ := par_scale (par_of hs' hσ hb hB e₂)
  obtain ⟨v, v0, hv1⟩ := par_scale (par_of hs' hσ hc hC e₃)
  have hu : pt a b c p q r = pt (sV σ A) (sV σ B) (sV σ C) (p / s) (q / t) (r / v) := by
    obtain ⟨x1, x2, x3⟩ := hs1 p
    obtain ⟨y1, y2, y3⟩ := ht1 q
    obtain ⟨z1, z2, z3⟩ := hv1 r
    simp only [pt]
    rw [x1, x2, x3, y1, y2, y3, z1, z2, z3]
  rw [hu] at hrow
  have hp' : 0 ≤ p / s := by positivity
  have hq' : 0 ≤ q / t := by positivity
  have hr' : 0 ≤ r / v := by positivity
  have h0' : δ 0 = 1 ∨ 0 < q / t + r / v := by
    refine h0.imp_right fun h => ?_
    rcases hq.eq_or_lt with rfl | hq
    · have : 0 < r := by linarith
      positivity
    · positivity
  have hpq' : 0 < p / s + q / t + r / v := by
    rcases hp.eq_or_lt with rfl | hp
    · rcases hq.eq_or_lt with rfl | hq
      · have : 0 < r := by linarith
        positivity
      · positivity
    · positivity
  generalize p / s = p at *
  generalize q / t = q at *
  generalize r / v = r at *
  have N := add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp' (hA.nb _ _ _ hrow))
    (mul_nonpos_of_nonneg_of_nonpos hq' (hB.nb _ _ _ hrow))) (mul_nonpos_of_nonneg_of_nonpos hr' (hC.nb _ _ _ hrow))
  rw [← tot_cmb] at N
  have hσ3 : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ2
  have e' : ∀ (N : Mt ℝ) (X : ℝ × ℝ × ℝ), tot N (pt A.2 B.2 C.2 p q r) (pt (sV σ A) (sV σ B) (sV σ C) p q r) X τ =
      tot N (0, 0, 0) (pt (sV σ A) (sV σ B) (sV σ C) p q r) X (0, 0, 0) := by
    intro N X; simp only [tot, pt, sV]; push_cast; ring
  rw [e', tot_eq] at N
  have P : ∀ e ∈ [1, 2, 3, 4, 6], e < 7 → 0 < frm (cM (Ms (sV σ A) (sV σ B) (sV σ C) A.1 B.1 C.1 e)) (pt w₁ w₂ w₃ p' q' r') := by
    intro e he he7
    have := T e he7
    rw [hδ' e he] at this
    exact frm_pos this.tst h1 h2 h3 h4 sz
  have haa : 0 ≤ frm (cM (cx (sV σ A) A.1)) (pt w₁ w₂ w₃ p' q' r') ∧
      (0 < frm (cM (cx (sV σ A) A.1)) (pt w₁ w₂ w₃ p' q' r') ∨ 0 < q + r) := by
    have t := T 0 (by norm_num)
    constructor
    · obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3, b4, b5, b6⟩ := t
      have d := (hδ 0).1
      exact frm_nonneg a1 a2 a3 (d.trans b1) (d.trans b2) (d.trans b3) (d.trans b4) (d.trans b5) (d.trans b6) h1 h2 h3 sz
    · refine h0'.imp_left fun h => ?_
      rw [h] at t
      exact frm_pos t.tst h1 h2 h3 h4 sz
  exact absurd N (not_le.mpr (six_pos hp' hq' hr' hpq' haa.1 haa.2 (P 2 (by simp) (by norm_num)) (P 6 (by simp) (by norm_num))
    (P 1 (by simp) (by norm_num)) (P 3 (by simp) (by norm_num)) (P 4 (by simp) (by norm_num))))

/-- The offset for positive digits. -/
def dP : ℕ → ℤ
  | 5 => 0
  | _ => 1
/-- The offset if the first corner is excluded. -/
def dE : ℕ → ℤ
  | 0 => 0
  | 5 => 0
  | _ => 1
theorem offP : ((nOffP : ℕ) : ℤ) = nOff - ∑ e ∈ Finset.range 7, dP e * (nX : ℤ) ^ e := by
  rw [packConsts.2.2.2.2.2.1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, dP]; ring
theorem offE : ((nOffE : ℕ) : ℤ) = nOff - ∑ e ∈ Finset.range 7, dE e * (nX : ℤ) ^ e := by
  rw [packConsts.2.2.2.2.2.2.1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, dE]; ring

/-! ### The trees -/

variable {D : Dat}

/-- `H` bounds the coordinates of all `x` in the cone with `|x| ≤ 1 / R`. -/
def SzOk (R H : ℕ) (w₁ w₂ w₃ : V3) : Prop :=
  ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r →
    (R : ℝ) ^ 2 * ((pt w₁ w₂ w₃ p q r).1 ^ 2 + (pt w₁ w₂ w₃ p q r).2.1 ^ 2 + (pt w₁ w₂ w₃ p q r).2.2 ^ 2) ≤ 1 → H * (p + q + r) ≤ 1

theorem cone_of_pchkK (hs : Sml rs) {a b c : V3} (ha : Sm (2 ^ 100) a) (hb : Sm (2 ^ 100) b) (hc : Sm (2 ^ 100) c) {ex : Bool} {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hpq : 0 < p + q + r) (hex : ex = true → 0 < q + r) :
    ∀ (t : PT) (H : ℕ) (w₁ w₂ w₃ : V3), SzOk D.R H w₁ w₂ w₃ →
      pchkK D.R (rs.map kr) (tv a) (tv b) (tv c) ex t H w₁ w₂ w₃ = true → ConeOk D rs (pt a b c p q r) w₁ w₂ w₃
  | .R t, H, w₁, w₂, w₃, z, h => by
    have ih := cone_of_pchkK hs ha hb hc hp hq hr hpq hex t H w₂ w₃ w₁ (fun p q r h1 h2 h3 h => by
      rw [← pt_rot] at h; linarith [z r p q h3 h1 h2 h]) h
    intro p' q' r' h1 h2 h3 h4 τ
    rw [pt_rot]
    exact ih q' r' p' h2 h3 h1 (by linarith) τ
  | .S l m, H, w₁, w₂, w₃, z, h => by
    simp only [pchkK, Bool.and_eq_true] at h
    have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    have il := cone_of_pchkK hs ha hb hc hp hq hr hpq hex l H _ _ _ (fun p q r h1 h2 h3 h => by
      rw [show pt w₁ w₂ (comb 1 1 w₂ w₃) p q r = pt w₁ w₂ w₃ p (q + r) r by
        simp only [pt, comb, Prod.mk.injEq]; push_cast; refine ⟨?_, ?_, ?_⟩ <;> ring] at h
      linarith only [z p (q + r) r h1 (by linarith) h3 h, mul_nonneg hH h3]) h.1
    have ir := cone_of_pchkK hs ha hb hc hp hq hr hpq hex m H _ _ _ (fun p q r h1 h2 h3 h => by
      rw [show pt w₁ (comb 1 1 w₂ w₃) w₃ p q r = pt w₁ w₂ w₃ p q (q + r) by
        simp only [pt, comb, Prod.mk.injEq]; push_cast; refine ⟨?_, ?_, ?_⟩ <;> ring] at h
      linarith only [z p q (q + r) h1 h2 (by linarith) h, mul_nonneg hH h2]) h.2
    exact split_cases (Q := fun x => ∀ τ : ℝ × ℝ × ℝ, (D.R : ℝ) ^ 2 * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ≤ 1 →
      ¬ ∀ s ∈ rs, rowv s.c s.P (pt a b c p q r) x τ ≤ 0) one_pos one_pos il ir
  | .H g d H t, _, w₁, w₂, w₃, _, h => by
    simp only [pchkK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hd, g₁⟩, g₂⟩, g₃⟩, hH⟩, h⟩ := h
    exact cone_of_pchkK hs ha hb hc hp hq hr hpq hex t H _ _ _ (fun p q r h1 h2 h3 h => size_bound hd g₁ g₂ g₃ hH h1 h2 h3 h) h
  | .L f l₁ l₂ l₃, H, w₁, w₂, w₃, z, h => fun p' q' r' h1 h2 h3 h4 τ hx =>
    cone_of_lf offP (fun e => by unfold dP; split <;> simp) (by simp [dP]) hs ha hb hc h hp hq hr hpq (Or.inl rfl) h1 h2 h3 h4
      (z p' q' r' h1 h2 h3 hx) τ
  | .E f l₁ l₂ l₃, H, w₁, w₂, w₃, z, h => fun p' q' r' h1 h2 h3 h4 τ hx => by
    simp only [pchkK, Bool.and_eq_true] at h
    exact cone_of_lf offE (fun e => by unfold dE; split <;> simp) (by simp [dE]) hs ha hb hc h.2 hp hq hr hpq (Or.inr (hex h.1)) h1 h2 h3 h4
      (z p' q' r' h1 h2 h3 hx) τ

theorem hO_ok (R : ℕ) {s₁ s₂ s₃ : ℤ} (h₁ : s₁ ∈ ({1024, -1024} : Set ℤ)) (h₂ : s₂ ∈ ({1024, -1024} : Set ℤ))
    (h₃ : s₃ ∈ ({1024, -1024} : Set ℤ)) : SzOk R (hO R) (s₁, 0, 0) (0, s₂, 0) (0, 0, s₃) := by
  have hH : 64 * hO R ≤ 37837 * R := Nat.mul_div_le _ _
  have hH' : (64 * (hO R : ℤ)) ≤ 37837 * R := by exact_mod_cast hH
  have k := mul_le_mul hH' hH' (by positivity) (by positivity)
  have n : (0 : ℤ) ≤ (R : ℤ) * R := by positivity
  intro p q r hp hq hr h
  refine size_bound (g := (s₁ / 1024, s₂ / 1024, s₃ / 1024)) (d := 1024) (R := R) (by norm_num) ?_ ?_ ?_ ?_ hp hq hr h <;>
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> norm_num [dot] <;> linarith only [k, n]

theorem rim_of {r : Rw} (hn₁ : Sm (2 ^ 30) r.n₁) (hn₂ : Sm (2 ^ 30) r.n₂) {a b c : V3} (ha : Sm (2 ^ 100) a) (hb : Sm (2 ^ 100) b)
    (hc : Sm (2 ^ 100) c)
    (h : rimOk (pk (tc a.1) (tc b.1) (tc c.1)) (pk (tc a.2.1) (tc b.2.1) (tc c.2.1)) (pk (tc a.2.2) (tc b.2.2) (tc c.2.2)) r = true) :
    (0 ≤ dot r.n₁ a ∧ 0 ≤ dot r.n₁ b ∧ 0 ≤ dot r.n₁ c) ∧ dot r.n₂ a ≤ 0 ∧ dot r.n₂ b ≤ 0 ∧ dot r.n₂ c ≤ 0 := by
  simp only [rimOk, Bool.and_eq_true] at h
  have x := Dg.pk (Rs.tc a.1) (Rs.tc b.1) (Rs.tc c.1)
  have y := Dg.pk (Rs.tc a.2.1) (Rs.tc b.2.1) (Rs.tc c.2.1)
  have z := Dg.pk (Rs.tc a.2.2) (Rs.tc b.2.2) (Rs.tc c.2.2)
  have B : ∀ {n v : V3}, Sm (2 ^ 30) n → Sm (2 ^ 100) v → |dot n v| ≤ 2 ^ 1022 := fun hn hv =>
    (a2 (a2 (ViewCover.abs_mul_le hn.1 hv.1) (ViewCover.abs_mul_le hn.2.1 hv.2.1)) (ViewCover.abs_mul_le hn.2.2 hv.2.2)).trans (by norm_num)
  have T : ∀ n : V3, Dg (d3 (tc n.1) (tc n.2.1) (tc n.2.2) _ _ _) (tri (dot n a) (dot n b) (dot n c)) := fun n =>
    (Dg.d3 (Rs.tc n.1) (Rs.tc n.2.1) (Rs.tc n.2.2) x y z).cong fun i => by unfold tri; split <;> simp [dot]
  have G : ∀ {x y z : ℤ}, |x| ≤ 2 ^ 1022 → |y| ≤ 2 ^ 1022 → |z| ≤ 2 ^ 1022 → ∀ e < 7, |tri x y z e| ≤ 2 ^ 1022 := by
    intro x y z hx hy hz e _
    unfold tri; split <;> first | assumption | simp
  have h1 := (T r.n₁).nonneg (G (B hn₁ ha) (B hn₁ hb) (B hn₁ hc)) h.1
  have h2 := ((Dg.mul Rs.nm1 (T r.n₂)).cong (b := tri (-dot r.n₂ a) (-dot r.n₂ b) (-dot r.n₂ c)) fun i => by unfold tri; split <;> simp).nonneg
    (G (by rw [abs_neg]; exact B hn₂ ha) (by rw [abs_neg]; exact B hn₂ hb) (by rw [abs_neg]; exact B hn₂ hc)) h.2
  exact ⟨⟨h1 0 (by norm_num), h1 1 (by norm_num), h1 3 (by norm_num)⟩, neg_nonneg.mp (h2 0 (by norm_num)), neg_nonneg.mp (h2 1 (by norm_num)),
    neg_nonneg.mp (h2 3 (by norm_num))⟩

/-- The table is small. -/
def TabSm (D : Dat) : Prop := ∀ r ∈ D.tab, Sm (2 ^ 30) r.n₁ ∧ Sm (2 ^ 30) r.n₂ ∧ Sm (2 ^ 30) r.c ∧ Sm (2 ^ 410) r.P
theorem tabSm_of (h : tabOk D = true) : TabSm D := by
  intro r hr
  have := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  exact ⟨by simpa using Sm.of h1, by simpa using Sm.of h2, by simpa using Sm.of h3, by simpa using Sm.of h4⟩

theorem noFit_of_pchkT (hD : TabSm D) (hpts : ∀ a ∈ D.pts, ∀ p : ℝ, 0 < p → NoFit D (pt a a a p 0 0)) :
    ∀ (t : QT) (a b c : V3), pchkT D t a b c = true →
      ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 < p + q + r → NoFit D (pt a b c p q r)
  | .R t, a, b, c, h => by
    have ih := noFit_of_pchkT hD hpts t _ _ _ h
    intro p q r h1 h2 h3 h4
    rw [pt_rot]
    exact ih q r p h2 h3 h1 (by linarith)
  | .S B G l m, a, b, c, h => by
    simp only [pchkT, fv_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact split_cases h.1.1 h.1.2 (noFit_of_pchkT hD hpts l _ _ _ h.2.1) (noFit_of_pchkT hD hpts m _ _ _ h.2.2)
  | .L rows k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇, a, b, c, h => by
    intro p q r hp hq hr hs
    simp only [pchkT, octs, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨sa, sb⟩, sc⟩, hv⟩, ⟨⟨⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩ := h
    have sa : Sm (2 ^ 100) a := by simpa using Sm.of sa
    have sb : Sm (2 ^ 100) b := by simpa using Sm.of sb
    have sc : Sm (2 ^ 100) c := by simpa using Sm.of sc
    by_cases hex : D.pts.contains a = true ∧ q + r = 0
    · have hq0 : q = 0 := by linarith [hex.2]
      have hr0 : r = 0 := by linarith [hex.2]
      have := hpts a (by simpa using hex.1) p (by linarith)
      subst hq0 hr0
      convert this using 1
      simp [pt]
    · have hex' : D.pts.contains a = true → 0 < q + r := fun h =>
        lt_of_le_of_ne (by linarith) fun h' => hex ⟨h, h'.symm⟩
      intro x τ hx hR hrow
      have hrow' : ∀ s ∈ rows.map fun i => D.tab.getD i noRow, rowv s.c s.P (pt a b c p q r) x τ ≤ 0 := by
        intro s hsm
        have hk := List.all_eq_true.mp hv s hsm
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hsm
        by_cases hi : i < D.tab.length
        · rw [List.getD_eq_getElem _ _ hi] at hk ⊢
          have hm := List.getElem_mem hi
          obtain ⟨⟨a1, b1, c1⟩, a2, b2, c2⟩ := rim_of (hD _ hm).1 (hD _ hm).2.1 sa sb sc hk
          have a1 : (0 : ℝ) ≤ (dot D.tab[i].n₁ a : ℤ) := by exact_mod_cast a1
          have a2 : ((dot D.tab[i].n₂ a : ℤ) : ℝ) ≤ 0 := by exact_mod_cast a2
          have b1 : (0 : ℝ) ≤ (dot D.tab[i].n₁ b : ℤ) := by exact_mod_cast b1
          have b2 : ((dot D.tab[i].n₂ b : ℤ) : ℝ) ≤ 0 := by exact_mod_cast b2
          have c1 : (0 : ℝ) ≤ (dot D.tab[i].n₁ c : ℤ) := by exact_mod_cast c1
          have c2 : ((dot D.tab[i].n₂ c : ℤ) : ℝ) ≤ 0 := by exact_mod_cast c2
          refine hrow _ hm ?_ ?_
          · rw [rdot_pt]; positivity
          · rw [rdot_pt]
            linarith [mul_nonpos_of_nonneg_of_nonpos hp a2, mul_nonpos_of_nonneg_of_nonpos hq b2,
              mul_nonpos_of_nonneg_of_nonpos hr c2]
        · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
          simp [rowv, noRow]
      have hsm : Sml (rows.map fun i => D.tab.getD i noRow) := by
        intro s hsm
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hsm
        by_cases hi : i < D.tab.length
        · rw [List.getD_eq_getElem _ _ hi]
          exact (hD _ (List.getElem_mem hi)).2.2
        · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
          simp [Sm, noRow]
      have m : (1024 : ℤ) ∈ ({1024, -1024} : Set ℤ) := by simp
      have m' : (-1024 : ℤ) ∈ ({1024, -1024} : Set ℤ) := by simp
      have K : ∀ t w₁ w₂ w₃, SzOk D.R (hO D.R) w₁ w₂ w₃ →
          pchkK D.R ((rows.map fun i => D.tab.getD i noRow).map kr) (tv a) (tv b) (tv c) (D.pts.contains a) t (hO D.R) w₁ w₂ w₃ = true →
          ConeOk D (rows.map fun i => D.tab.getD i noRow) (pt a b c p q r) w₁ w₂ w₃ :=
        fun t w₁ w₂ w₃ z h => cone_of_pchkK hsm sa sb sc hp hq hr hs hex' t _ w₁ w₂ w₃ z h
      refine octant (Q := fun x => (D.R : ℝ) ^ 2 * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ≤ 1 →
        ¬ ∀ s ∈ rows.map fun i => D.tab.getD i noRow, rowv s.c s.P (pt a b c p q r) x τ ≤ 0) ?_ x hx hR hrow'
      rintro s₁ (rfl | rfl) s₂ (rfl | rfl) s₃ (rfl | rfl) p' q' r' h1 h2 h3 h4
      · exact K _ _ _ _ (hO_ok _ m m m) h₀ p' q' r' h1 h2 h3 h4 τ
      · exact K _ _ _ _ (hO_ok _ m m m') h₁ p' q' r' h1 h2 h3 h4 τ
      · exact K _ _ _ _ (hO_ok _ m m' m) h₂ p' q' r' h1 h2 h3 h4 τ
      · exact K _ _ _ _ (hO_ok _ m m' m') h₃ p' q' r' h1 h2 h3 h4 τ
      · exact K _ _ _ _ (hO_ok _ m' m m) h₄ p' q' r' h1 h2 h3 h4 τ
      · exact K _ _ _ _ (hO_ok _ m' m m') h₅ p' q' r' h1 h2 h3 h4 τ
      · exact K _ _ _ _ (hO_ok _ m' m' m) h₆ p' q' r' h1 h2 h3 h4 τ
      · exact K _ _ _ _ (hO_ok _ m' m' m') h₇ p' q' r' h1 h2 h3 h4 τ

/-- **The test is sound.** -/
theorem good_of_pchk (hD : tabOk D = true) (hpts : ∀ a ∈ D.pts, ∀ p : ℝ, 0 < p → NoFit D (pt a a a p 0 0)) :
    ∀ (t : WT) (hs : List V3), pchk D t hs = true → Good D hs
  | .U z l r, hs, h => by
    simp only [pchk, Bool.and_eq_true] at h
    exact good_split z (good_of_pchk hD hpts l _ h.1) (good_of_pchk hD hpts r _ h.2)
  | .T i j k a b c t, hs, h => by
    simp only [pchk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁₁, h₁₂⟩, h₁₃⟩, h₂₁⟩, h₂₂⟩, h₂₃⟩, h₃₁⟩, h₃₂⟩, h₃₃⟩, ht⟩ := h
    intro u hu hg
    have e := eq_pt h₁₁ h₁₂ h₁₃ h₂₁ h₂₂ h₂₃ h₃₁ h₃₂ h₃₃ u
    have p₁ : (0 : ℝ) < (dot (hs.getD i (0, 0, 0)) a : ℤ) := by exact_mod_cast h₁₁
    have p₂ : (0 : ℝ) < (dot (hs.getD j (0, 0, 0)) b : ℤ) := by exact_mod_cast h₂₂
    have p₃ : (0 : ℝ) < (dot (hs.getD k (0, 0, 0)) c : ℤ) := by exact_mod_cast h₃₃
    have q₁ := div_nonneg (rdot_getD hg i) p₁.le
    have q₂ := div_nonneg (rdot_getD hg j) p₂.le
    have q₃ := div_nonneg (rdot_getD hg k) p₃.le
    rw [e]
    refine noFit_of_pchkT (tabSm_of hD) hpts t a b c ht _ _ _ q₁ q₂ q₃ ?_
    rcases (add_nonneg (add_nonneg q₁ q₂) q₃).eq_or_lt with h0 | h0
    · refine absurd ?_ hu
      rw [e, show rdot (hs.getD i (0, 0, 0)) u / (dot (hs.getD i (0, 0, 0)) a : ℤ) = 0 by linarith,
        show rdot (hs.getD j (0, 0, 0)) u / (dot (hs.getD j (0, 0, 0)) b : ℤ) = 0 by linarith,
        show rdot (hs.getD k (0, 0, 0)) u / (dot (hs.getD k (0, 0, 0)) c : ℤ) = 0 by linarith]
      simp [pt]
    · exact h0

/-- One view, as a triangle with three equal corners. Here no view is excluded. -/
theorem noFit_point_pack {R : ℕ} {tab : List Rw} {pts : List V3} (hD : tabOk ⟨R, tab, pts⟩ = true) {a : V3} {t : QT}
    (h : pchkT ⟨R, tab, []⟩ t a a a = true) (p : ℝ) (hp : 0 < p) : NoFit ⟨R, tab, pts⟩ (pt a a a p 0 0) :=
  noFit_of_pchkT (D := ⟨R, tab, []⟩) (tabSm_of hD) (by simp) t a a a h p 0 0 hp.le le_rfl le_rfl (by linarith)

end MinimalityExtra.NearCover
