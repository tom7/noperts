module

public import MinimalityExtra.ViewCover
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Rify

/-!
# Covers of the views by certificates, for 14 points with large coordinates

This is the test of `MinimalityExtra.ViewCover` for 14 points instead of seven, and for integer coordinates up to
`2 ^ 403` instead of `2 ^ 10`. A polytope given by a few planes with small coefficients has rational vertices, and over a common
denominator their coordinates are large. The kernel multiplies large numbers quickly, so the test stays cheap. A solid
with fewer vertices is padded with the origin, which must not be a vertex.

The digits have 432 bits for the heights and 1300 bits for the minors. The tables of the points are packed more
tightly than in `ViewCover`: one number for each coordinate.
-/

@[expose] public section

set_option exponentiation.threshold 20000

namespace MinimalityExtra.WideCover
open ViewCover (V3 FR FD MR TR six FR_diag FD_polar cast_FD MR_bound hgt hgtR dt below Extr isMid spd Bad row_of_extr
  six_sound Cov modEq_of_eq abs_mul_le digit testBit_of_land nmem mem_of_nmem)

/-! ### Rows with 16 vertex numbers -/

/-- A direction `(a, b)` and a vertex `i`, packed into the number `((a + 1024) 2048 + b + 1024) 16 + i`. -/
def ra (n : ℕ) : ℤ := ((n >>> 15 % 2048 : ℕ) : ℤ) - 1024
def rb (n : ℕ) : ℤ := ((n >>> 4 % 2048 : ℕ) : ℤ) - 1024
def rv (P : List V3) (n : ℕ) : V3 := P.getD (n % 16) (0, 0, 0)

/-- The row is known, or its vertex is the only extreme one. -/
def OkRow (P : List V3) (fs : List ℕ) (p q r : V3) (n : ℕ) : Prop :=
  n ∈ fs ∨ Extr P p q r (ra n) (rb n) (n % 16) (n % 16)

def wt (n : ℕ) (v : V3) : ℤ := ra n * v.1 + rb n * v.2.1

def Leaf (P : List V3) (p q r : V3) (r0 r1 r2 r3 r4 r5 : ℕ) : Prop :=
  six (ra r0) (rb r0) (wt r0 (rv P r0)) (dt p (rv P r0)) (dt q (rv P r0)) (dt r (rv P r0))
    (ra r1) (rb r1) (wt r1 (rv P r1)) (dt p (rv P r1)) (dt q (rv P r1)) (dt r (rv P r1))
    (ra r2) (rb r2) (wt r2 (rv P r2)) (dt p (rv P r2)) (dt q (rv P r2)) (dt r (rv P r2))
    (ra r3) (rb r3) (wt r3 (rv P r3)) (dt p (rv P r3)) (dt q (rv P r3)) (dt r (rv P r3))
    (ra r4) (rb r4) (wt r4 (rv P r4)) (dt p (rv P r4)) (dt q (rv P r4)) (dt r (rv P r4))
    (ra r5) (rb r5) (wt r5 (rv P r5)) (dt p (rv P r5)) (dt q (rv P r5)) (dt r (rv P r5))

/-- The row `n` does not move outward. -/
def Row (P : List V3) (x y z w0 w1 w2 t0 t1 t2 : ℝ) (n : ℕ) : Prop :=
  spd (rb n * z) (-(ra n * z)) (ra n * y - rb n * x) w0 w1 w2 t0 t1 t2 (rv P n) ≤ 0

/-- At the views of the cone over the triangle there is no bad motion that satisfies the rows `fs`. -/
def Good (P : List V3) (fs : List ℕ) (p q r : V3) : Prop :=
  ∀ s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 : ℝ, 0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → 0 < z →
    x = s0 * p.1 + s1 * q.1 + s2 * r.1 → y = s0 * p.2.1 + s1 * q.2.1 + s2 * r.2.1 →
    z = s0 * p.2.2 + s1 * q.2.2 + s2 * r.2.2 →
    Bad P x y z w0 w1 w2 t0 t1 t2 → (∀ n ∈ fs, Row P x y z w0 w1 w2 t0 t1 t2 n) →
    w0 = 0 ∧ w1 = 0 ∧ w2 = 0

theorem good_leaf {P : List V3} {fs : List ℕ} {p q r : V3} {r0 r1 r2 r3 r4 r5 : ℕ}
    (k0 : OkRow P fs p q r r0) (k1 : OkRow P fs p q r r1) (k2 : OkRow P fs p q r r2)
    (k3 : OkRow P fs p q r r3) (k4 : OkRow P fs p q r r4) (k5 : OkRow P fs p q r r5)
    (hl : Leaf P p q r r0 r1 r2 r3 r4 r5) : Good P fs p q r := by
  intro s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 h0 h1 h2 hz ex ey ez hB hf
  have key : ∀ n ∈ [r0, r1, r2, r3, r4, r5], OkRow P fs p q r n →
      (s0 * (dt p (rv P n) : ℝ) + s1 * dt q (rv P n) + s2 * dt r (rv P n)) * ra n * w0 +
      (s0 * (dt p (rv P n) : ℝ) + s1 * dt q (rv P n) + s2 * dt r (rv P n)) * rb n * w1 +
      ra n * (y * t2 - z * t1) + rb n * (z * t0 - x * t2) + wt n (rv P n) * (-(x * w0 + y * w1 + z * w2)) ≤ 0 := by
    intro n hn hk
    have hr : Row P x y z w0 w1 w2 t0 t1 t2 n := by
      rcases hk with h | h
      · exact hf _ h
      · rcases row_of_extr h h0 h1 h2 hz ex ey ez hB with h | h <;> exact h
    refine le_trans (le_of_eq ?_) hr
    subst ex ey ez
    simp only [spd, dt, wt]
    push_cast
    ring
  have ht : 0 < s0 + s1 + s2 := by
    by_contra hc
    have e0 : s0 = 0 := by linarith
    have e1 : s1 = 0 := by linarith
    have e2 : s2 = 0 := by linarith
    rw [ez, e0, e1, e2] at hz
    simp at hz
  obtain ⟨a, b, c⟩ := six_sound hl h0 h1 h2 ht (key r0 (by simp) k0) (key r1 (by simp) k1)
    (key r2 (by simp) k2) (key r3 (by simp) k3) (key r4 (by simp) k4) (key r5 (by simp) k5)
  refine ⟨a, b, ?_⟩
  rw [a, b] at c
  have : z * w2 = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hz.ne'

/-- Bisecting a triangle. -/
theorem Good.bisect {P : List V3} {fs : List ℕ} {p q r m : V3} (hm : isMid m q r = true)
    (h1 : Good P fs p q m) (h2 : Good P fs p m r) : Good P fs p q r := by
  simp only [isMid, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨e1, e2⟩, e3⟩ := hm
  rify at e1 e2 e3
  intro s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 g0 g1 g2 hz ex ey ez hB hf
  rcases le_total s2 s1 with h | h
  · refine h1 s0 (s1 - s2) (2 * s2) x y z w0 w1 w2 t0 t1 t2 g0 (by linarith) (by linarith) hz ?_ ?_ ?_ hB hf
    · rw [ex]; linear_combination -s2 * e1
    · rw [ey]; linear_combination -s2 * e2
    · rw [ez]; linear_combination -s2 * e3
  · refine h2 s0 (2 * s1) (s2 - s1) x y z w0 w1 w2 t0 t1 t2 g0 (by linarith) (by linarith) hz ?_ ?_ ?_ hB hf
    · rw [ex]; linear_combination -s1 * e1
    · rw [ey]; linear_combination -s1 * e2
    · rw [ez]; linear_combination -s1 * e3

/-- The corners can be rotated. -/
theorem Good.rot {P : List V3} {fs : List ℕ} {p q r : V3} (h : Good P fs q r p) : Good P fs p q r := by
  intro s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 g0 g1 g2 hz ex ey ez hB hf
  exact h s1 s2 s0 x y z w0 w1 w2 t0 t1 t2 g1 g2 g0 hz (by rw [ex]; ring) (by rw [ey]; ring)
    (by rw [ez]; ring) hB hf

theorem good_split {P : List V3} {fs : List ℕ} {p q r : V3} {m n : ℕ}
    (ea : ra m = ra n) (eb : rb m = rb n)
    (he : Extr P p q r (ra m) (rb m) (m % 16) (n % 16))
    (h1 : Good P (m :: fs) p q r) (h2 : Good P (n :: fs) p q r) : Good P fs p q r := by
  intro s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 g0 g1 g2 hz ex ey ez hB hf
  rcases row_of_extr he g0 g1 g2 hz ex ey ez hB with h | h
  · refine h1 s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 g0 g1 g2 hz ex ey ez hB fun k hk => ?_
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h
    · exact hf k hk
  · refine h2 s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 g0 g1 g2 hz ex ey ez hB fun k hk => ?_
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [ea, eb] at h; exact h
    · exact hf k hk

/-! ### The test, with natural numbers only -/

/-- `B ^ 42 - 1` divided by `B ^ k - 1`, for the base `B = 2 ^ 432` of the heights. -/
def rep (k : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 18144) 1) (Nat.sub (Nat.pow 2 (432 * k)) 1)
/-- `-1` modulo `2 ^ 18144`. -/
def h1 : ℕ := Nat.sub (Nat.pow 2 18144) 1

/-- Packed data of the points `v`. The numbers `Z i`, `NZ i`, `Y i`, `X i` have the digits
`(v i - v j)₂`, its negative, `-2048 (v i - v j)₁` and `2048 (v i - v j)₀`, in base `2 ^ 432`, at the places `3 j`,
the last two also at `3 j + 1` and `3 j + 2`. `V0 i`, `V1 i`, `V2 i` are `(v i)₀`, `(v i)₁`, `2048 (1 + 2 ^ 1300 + 2 ^ 3900) (v i)₂`. -/
structure Tab where
  (Z NZ Y X V0 V1 V2 : ℕ → ℕ)

/-- Field number `i` of a table with fields of 1296 bits. -/
def fld (t i : ℕ) : ℕ := Nat.mod (.shiftRight t (.mul 1296 i)) (.pow 2 1296)
/-- Entry `i` minus all entries. -/
def dif (t i : ℕ) : ℕ := Nat.mod (.add (.mul (fld t i) (rep 3)) (.mul h1 t)) (.pow 2 18144)
/-- The data from three tables, one for each coordinate. The entries are the coordinates plus `2 ^ 431`. -/
def mkTab (tx ty tz : ℕ) : Tab where
  Z i := dif tz i
  NZ i := .mul h1 (dif tz i)
  Y i := .mul (.mul h1 (.mul 2048 (.add (.add 1 (.pow 2 432)) (.pow 2 864)))) (dif ty i)
  X i := .mul (.mul 2048 (.add (.add 1 (.pow 2 432)) (.pow 2 864))) (dif tx i)
  V0 i := .add (fld tx i) (.sub (.pow 2 9100) (.pow 2 431))
  V1 i := .add (fld ty i) (.sub (.pow 2 9100) (.pow 2 431))
  V2 i := .mul (.mul 2048 (.add (.add 1 (.pow 2 1300)) (.pow 2 3900))) (.add (fld tz i) (.sub (.pow 2 9100) (.pow 2 431)))

/-- The modulus `2 ^ 9100`. -/
def nN : ℕ := Nat.pow 2 9100
/-- `-1` modulo `2 ^ 9100`. -/
def nm1 : ℕ := Nat.sub (Nat.pow 2 9100) 1
/-- `-1024` modulo `2 ^ 9100`. -/
def n1024 : ℕ := Nat.sub (Nat.pow 2 9100) 1024
/-- `-1024` modulo `2 ^ 18144`. -/
def h1024 : ℕ := Nat.sub (Nat.pow 2 18144) 1024
/-- `-2048 (1 + 2 ^ 432 + 2 ^ 864)` modulo `2 ^ 18144`. -/
def nU : ℕ := Nat.sub (Nat.pow 2 18144) (.mul 2048 (.add (.add 1 (.pow 2 432)) (.pow 2 864)))
/-- `-2048 (1 + 2 ^ 1300 + 2 ^ 3900)` modulo `2 ^ 9100`. -/
def nP : ℕ := Nat.sub (Nat.pow 2 9100) (.mul 2048 (.add (.add 1 (.pow 2 1300)) (.pow 2 3900)))
/-- The offsets for the heights: `2 ^ 431 - 1` for each digit, and `2 ^ 431` for the vertex `i` itself. -/
def nOff (i : ℕ) : ℕ := .add (.mul (.sub (.pow 2 431) 1) (rep 1)) (.shiftLeft (.add (.add 1 (.pow 2 432)) (.pow 2 864)) (.mul 1296 i))
/-- The highest bits of all 42 digits. -/
def nMsk : ℕ := .mul (.pow 2 431) (rep 1)
/-- The highest bits of the first three digits. -/
def nTop : ℕ := .mul (.pow 2 431) (.add (.add 1 (.pow 2 432)) (.pow 2 864))
/-- The offset `2 ^ 1299 - 1` for each of the seven digits of a minor. -/
def nOff2 : ℕ := .mul (.sub (.pow 2 1299) 1) (.div (.sub (.pow 2 9100) 1) (.sub (.pow 2 1300) 1))
/-- The highest bits of the digits 0, 1, 2, 3, 4, 6. -/
def nMsk2 : ℕ := .mul (.pow 2 1299) (.sub (.div (.sub (.pow 2 9100) 1) (.sub (.pow 2 1300) 1)) (.pow 2 6500))

def mM (a b' a' c : ℕ) : ℕ := .mod (.add (.mul a b') (.mul a' c)) nN
def mT (w0 m12 x1 m02 w2 m01 : ℕ) : ℕ := .mod (.add (.add (.mul w0 m12) (.mul x1 m02)) (.mul w2 m01)) nN
def mE (d d' m : ℕ) : ℕ := .mod (.mul (.mod (.mul d d') nN) m) nN
def tst (x : ℕ) : Bool := Nat.beq (Nat.land (Nat.add x nOff2) nMsk2) nMsk2
/-- A `5 × 5` minor, from `eᵢⱼ = dᵢ dⱼ (aᵢ bⱼ - aⱼ bᵢ)` and the complementary `3 × 3` minors. -/
def lam (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 t234 t134 t124 t123 t034 t024 t023 t014 t013 t012 : ℕ) : ℕ :=
  .add (.add (.add (.add (.add (.add (.mul e01 t234) (.mul e03 t124)) (.mul e12 t034)) (.mul e14 t023)) (.mul e23 t014)) (.mul e34 t012))
    (.mul nm1 (.add (.add (.add (.mul e02 t134) (.mul e04 t123)) (.mul e13 t024)) (.mul e24 t013)))
/-- The negative of `lam`. -/
def lamN (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 t234 t134 t124 t123 t034 t024 t023 t014 t013 t012 : ℕ) : ℕ :=
  .add (.add (.add (.add (.mul e02 t134) (.mul e04 t123)) (.mul e13 t024)) (.mul e24 t013))
    (.mul nm1 (.add (.add (.add (.add (.add (.mul e01 t234) (.mul e03 t124)) (.mul e12 t034)) (.mul e14 t023)) (.mul e23 t014)) (.mul e34 t012)))
def det6c (e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 t012 t013 t014 t015 t023 t024 t025 t034 t035 t045 t123 t124 t125 t134 t135 t145 t234 t235 t245 t345 : ℕ) : Bool :=
  tst (lam e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 t345 t245 t235 t234 t145 t135 t134 t125 t124 t123) && tst (lamN e02 e03 e04 e05 e23 e24 e25 e34 e35 e45 t345 t245 t235 t234 t045 t035 t034 t025 t024 t023) && tst (lam e01 e03 e04 e05 e13 e14 e15 e34 e35 e45 t345 t145 t135 t134 t045 t035 t034 t015 t014 t013) && tst (lamN e01 e02 e04 e05 e12 e14 e15 e24 e25 e45 t245 t145 t125 t124 t045 t025 t024 t015 t014 t012) && tst (lam e01 e02 e03 e05 e12 e13 e15 e23 e25 e35 t235 t135 t125 t123 t035 t025 t023 t015 t013 t012) && tst (lamN e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 t234 t134 t124 t123 t034 t024 t023 t014 t013 t012)
def det6b (w0 d0 w1 x1 d1 w2 x2 d2 w3 x3 d3 w4 x4 d4 w5 d5 m01 m02 m03 m04 m05 m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 : ℕ) : Bool :=
  det6c (mE d0 d1 m01) (mE d0 d2 m02) (mE d0 d3 m03) (mE d0 d4 m04) (mE d0 d5 m05) (mE d1 d2 m12) (mE d1 d3 m13) (mE d1 d4 m14) (mE d1 d5 m15) (mE d2 d3 m23) (mE d2 d4 m24) (mE d2 d5 m25) (mE d3 d4 m34) (mE d3 d5 m35) (mE d4 d5 m45)
    (mT w0 m12 x1 m02 w2 m01) (mT w0 m13 x1 m03 w3 m01) (mT w0 m14 x1 m04 w4 m01) (mT w0 m15 x1 m05 w5 m01) (mT w0 m23 x2 m03 w3 m02) (mT w0 m24 x2 m04 w4 m02) (mT w0 m25 x2 m05 w5 m02) (mT w0 m34 x3 m04 w4 m03) (mT w0 m35 x3 m05 w5 m03) (mT w0 m45 x4 m05 w5 m04) (mT w1 m23 x2 m13 w3 m12) (mT w1 m24 x2 m14 w4 m12) (mT w1 m25 x2 m15 w5 m12) (mT w1 m34 x3 m14 w4 m13) (mT w1 m35 x3 m15 w5 m13) (mT w1 m45 x4 m15 w5 m14) (mT w2 m34 x3 m24 w4 m23) (mT w2 m35 x3 m25 w5 m23) (mT w2 m45 x4 m25 w5 m24) (mT w3 m45 x4 m35 w5 m34)
/-- The six minors of the rows `(d a, d b, a, b, w)`; `c = -b`, `x = -w`. -/
def det6 (a0 c0 w0 d0 a1 b1 c1 w1 x1 d1 a2 b2 c2 w2 x2 d2 a3 b3 c3 w3 x3 d3 a4 b4 c4 w4 x4 d4 a5 b5 w5 d5 : ℕ) : Bool :=
  det6b w0 d0 w1 x1 d1 w2 x2 d2 w3 x3 d3 w4 x4 d4 w5 d5
    (mM a0 b1 a1 c0) (mM a0 b2 a2 c0) (mM a0 b3 a3 c0) (mM a0 b4 a4 c0) (mM a0 b5 a5 c0) (mM a1 b2 a2 c1) (mM a1 b3 a3 c1) (mM a1 b4 a4 c1) (mM a1 b5 a5 c1) (mM a2 b3 a3 c2) (mM a2 b4 a4 c2) (mM a2 b5 a5 c2) (mM a3 b4 a4 c3) (mM a3 b5 a5 c3) (mM a4 b5 a5 c4)

def nA (n : ℕ) : ℕ := Nat.add (Nat.mod (Nat.shiftRight n 15) 2048) n1024
def nB (n : ℕ) : ℕ := Nat.add (Nat.mod (Nat.shiftRight n 4) 2048) n1024
def hA (n : ℕ) : ℕ := Nat.add (Nat.mod (Nat.shiftRight n 15) 2048) h1024
def hB (n : ℕ) : ℕ := Nat.add (Nat.mod (Nat.shiftRight n 4) 2048) h1024
def nI (n : ℕ) : ℕ := Nat.mod n 16

/-- The heights of the vertex `s` minus the heights of all vertices, plus the offset. -/
def rowT (T : Tab) (a b s Ux Uy : ℕ) : ℕ :=
  .add (.add (.mul a (.add (.mod (.mul Uy (T.Z s)) (.pow 2 18144)) (T.Y s)))
    (.mul b (.add (T.X s) (.mod (.mul Ux (T.NZ s)) (.pow 2 18144))))) (nOff s)

def rowOk (T : Tab) (fs : List ℕ) (Ux Uy n : ℕ) : Bool :=
  Nat.ble (nI n) 13 &&
    (Nat.beq (Nat.land (rowT T (hA n) (hB n) (nI n) Ux Uy) nMsk) nMsk || nmem n fs)

def nW (T : Tab) (a b s : ℕ) : ℕ := .add (.mul a (T.V0 s)) (.mul b (T.V1 s))
def nD (T : Tab) (Px Py s : ℕ) : ℕ :=
  .add (.add (.mul Px (T.V0 s)) (.mul Py (T.V1 s))) (T.V2 s)

/-- The test of a leaf with the rows `r0`, …, `r5`. The corners are packed in `Ux`, `Uy` for the heights, and in `Px`, `Py` for the minors. -/
def leaf2 (T : Tab) (fs : List ℕ) (Ux Uy Px Py r0 r1 r2 r3 r4 r5 : ℕ) : Bool :=
  rowOk T fs Ux Uy r0 && rowOk T fs Ux Uy r1 && rowOk T fs Ux Uy r2 && rowOk T fs Ux Uy r3 && rowOk T fs Ux Uy r4 && rowOk T fs Ux Uy r5 &&
    det6 (nA r0) (.mul nm1 (nB r0)) (nW T (nA r0) (nB r0) (nI r0)) (nD T Px Py (nI r0))
      (nA r1) (nB r1) (.mul nm1 (nB r1)) (nW T (nA r1) (nB r1) (nI r1)) (.mul nm1 (nW T (nA r1) (nB r1) (nI r1))) (nD T Px Py (nI r1))
      (nA r2) (nB r2) (.mul nm1 (nB r2)) (nW T (nA r2) (nB r2) (nI r2)) (.mul nm1 (nW T (nA r2) (nB r2) (nI r2))) (nD T Px Py (nI r2))
      (nA r3) (nB r3) (.mul nm1 (nB r3)) (nW T (nA r3) (nB r3) (nI r3)) (.mul nm1 (nW T (nA r3) (nB r3) (nI r3))) (nD T Px Py (nI r3))
      (nA r4) (nB r4) (.mul nm1 (nB r4)) (nW T (nA r4) (nB r4) (nI r4)) (.mul nm1 (nW T (nA r4) (nB r4) (nI r4))) (nD T Px Py (nI r4))
      (nA r5) (nB r5) (nW T (nA r5) (nB r5) (nI r5)) (nD T Px Py (nI r5))

/-- The coordinates of three corners as digits. -/
def pU (p q r : ℕ) : ℕ := .add (.add (.add p (.shiftLeft q 432)) (.shiftLeft r 864)) nU
def pP (p q r : ℕ) : ℕ := .add (.add (.add p (.shiftLeft q 1300)) (.shiftLeft r 3900)) nP
/-- Row number `s / 26` of a leaf. -/
def rw6 (n s : ℕ) : ℕ := Nat.mod (.shiftRight n s) 67108864

def leafOk (T : Tab) (n : ℕ) (fs : List ℕ) (px py qx qy rx ry : ℕ) : Bool :=
  leaf2 T fs (pU px qx rx) (pU py qy ry) (pP px qx rx) (pP py qy ry)
    (rw6 n 0) (rw6 n 26) (rw6 n 52) (rw6 n 78) (rw6 n 104) (rw6 n 130)

/-- Vertex `s / 1296` is lower at all three corners, for one of the two numbers. -/
def blk (t t' s : ℕ) : Bool :=
  Nat.beq (Nat.land (.shiftRight t s) nTop) nTop || Nat.beq (Nat.land (.shiftRight t' s) nTop) nTop
def blks (t t' : ℕ) : Bool :=
  blk t t' 0 && blk t t' 1296 && blk t t' 2592 && blk t t' 3888 && blk t t' 5184 && blk t t' 6480 && blk t t' 7776 && blk t t' 9072 && blk t t' 10368 && blk t t' 11664 && blk t t' 12960 && blk t t' 14256 && blk t t' 15552 && blk t t' 16848
def splitOk (T : Tab) (m n Ux Uy : ℕ) : Bool :=
  Nat.beq (Nat.div m 16) (Nat.div n 16) && Nat.ble (nI m) 13 && Nat.ble (nI n) 13 &&
    blks (rowT T (hA m) (hB m) (nI m) Ux Uy) (rowT T (hA m) (hB m) (nI n) Ux Uy)

def nmid (p q : ℕ) : ℕ := Nat.div (Nat.add p q) 2
def even2 (p q : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add p q) 2) 0

/-- The test of a tree. The corners are `(px - 2048, py - 2048, 2048)` and so on. -/
noncomputable def check (T : Tab) (t : Cov) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Cov.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun n fs px py qx qy rx ry => leafOk T n fs px py qx qy rx ry)
    (fun _ _ c d fs px py qx qy rx ry => even2 qx rx && even2 qy ry &&
      c fs px py qx qy (nmid qx rx) (nmid qy ry) && d fs px py (nmid qx rx) (nmid qy ry) rx ry)
    (fun _ _ c d fs px py qx qy rx ry => even2 rx px && even2 ry py &&
      c fs qx qy rx ry (nmid rx px) (nmid ry py) && d fs qx qy (nmid rx px) (nmid ry py) px py)
    (fun _ _ c d fs px py qx qy rx ry => even2 px qx && even2 py qy &&
      c fs rx ry px py (nmid px qx) (nmid py qy) && d fs rx ry (nmid px qx) (nmid py qy) qx qy)
    (fun m n _ _ c d fs px py qx qy rx ry => splitOk T m n (pU px qx rx) (pU py qy ry) &&
      c (m :: fs) px py qx qy rx ry && d (n :: fs) px py qx qy rx ry) t

/-! ### The test is correct -/

/-! #### Minors -/

theorem consts2 : ((nN : ℕ) : ℤ) = (2 ^ (1299 + 1)) ^ 7 ∧ nm1 + 1 = nN ∧
    ((nOff2 : ℕ) : ℤ) = (2 ^ 1299 - 1) * (1 + (2 ^ (1299 + 1)) ^ 1 + (2 ^ (1299 + 1)) ^ 2 +
      (2 ^ (1299 + 1)) ^ 3 + (2 ^ (1299 + 1)) ^ 4 + (2 ^ (1299 + 1)) ^ 5 + (2 ^ (1299 + 1)) ^ 6) ∧
    ∀ m < 7, m ≠ 5 → nMsk2.testBit ((1299 + 1) * m + 1299) = true := by decide +kernel

theorem cast_mod (a : ℕ) : ((Nat.mod a nN : ℕ) : ZMod nN) = a := ZMod.natCast_mod a nN

theorem cast_nm1 : ((nm1 : ℕ) : ZMod nN) = -1 := by
  have : ((nm1 + 1 : ℕ) : ZMod nN) = 0 := by rw [consts2.2.1]; exact ZMod.natCast_self nN
  push_cast at this
  linear_combination this

/-- `X = 2 ^ 1300`, the base for the minors. -/
abbrev bX : ℤ := 2 ^ (1299 + 1)

theorem tst_sound {x : ℕ} {k0 k1 k2 k3 k4 k6 : ℤ}
    (hx : (x : ZMod nN) = ((k0 + k1 * bX + k2 * bX ^ 2 + k3 * bX ^ 3 + k4 * bX ^ 4 + k6 * bX ^ 6 : ℤ) : ZMod nN))
    (h0 : |k0| ≤ 2 ^ 1298) (h1 : |k1| ≤ 2 ^ 1298) (h2 : |k2| ≤ 2 ^ 1298) (h3 : |k3| ≤ 2 ^ 1298) (h4 : |k4| ≤ 2 ^ 1298)
    (h6 : |k6| ≤ 2 ^ 1298) (h : tst x = true) : 0 < k0 ∧ 0 < k1 ∧ 0 < k2 ∧ 0 < k3 ∧ 0 < k4 ∧ 0 < k6 := by
  have hx' := hx
  rw [← Int.cast_natCast (R := ZMod nN) x, ZMod.intCast_eq_intCast_iff] at hx'
  let k : ℕ → ℤ := fun m => match m with
    | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | 4 => k4 | 5 => 0 | _ => k6
  have hk : ∀ m < 7, |k m| ≤ 2 ^ 1298 := by
    intro m hm
    interval_cases m
    exacts [h0, h1, h2, h3, h4, by simp [k], h6]
  have key : ∀ m < 7, m ≠ 5 → 0 < k m := by
    intro m hm h5
    have hd := digit (s := 1299) (n := 7) (K := x + nOff2) (z := fun m => k m + (2 ^ 1299 - 1)) ?_ ?_ ?_ hm
      (testBit_of_land h (consts2.2.2.2 m hm h5))
    · omega
    · intro m hm
      have := (abs_le.mp (hk m hm)).1
      omega
    · intro m hm
      have := (abs_le.mp (hk m hm)).2
      omega
    · rw [← consts2.1, Nat.cast_add, consts2.2.2.1]
      refine (hx'.add_right _).trans (modEq_of_eq ?_)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, k]
      ring
  exact ⟨key 0 (by omega) (by omega), key 1 (by omega) (by omega), key 2 (by omega) (by omega),
    key 3 (by omega) (by omega), key 4 (by omega) (by omega), key 6 (by omega) (by omega)⟩

theorem TR_bound {a b w a' b' w' a'' b'' w'' : ℤ} (h1 : |a| ≤ 1024) (h2 : |b| ≤ 1024) (h3 : |a'| ≤ 1024)
    (h4 : |b'| ≤ 1024) (h5 : |a''| ≤ 1024) (h6 : |b''| ≤ 1024) (g1 : |w| ≤ 2 ^ 414) (g2 : |w'| ≤ 2 ^ 414) (g3 : |w''| ≤ 2 ^ 414) :
    |TR a b w a' b' w' a'' b'' w''| ≤ 2 ^ 437 := by
  have p := abs_le.mp (abs_mul_le g1 (MR_bound h3 h4 h5 h6))
  have q := abs_le.mp (abs_mul_le g2 (MR_bound h1 h2 h5 h6))
  have r := abs_le.mp (abs_mul_le g3 (MR_bound h1 h2 h3 h4))
  rw [TR, abs_le]
  constructor <;> linarith [p.1, p.2, q.1, q.2, r.1, r.2]

theorem FR_bound {a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4 : ℤ}
    (ha0 : |a0| ≤ 1024) (hb0 : |b0| ≤ 1024) (hw0 : |w0| ≤ 2 ^ 414) (hd0 : |d0| ≤ 2 ^ 416) (he0 : |e0| ≤ 2 ^ 416) (ha1 : |a1| ≤ 1024) (hb1 : |b1| ≤ 1024) (hw1 : |w1| ≤ 2 ^ 414) (hd1 : |d1| ≤ 2 ^ 416) (he1 : |e1| ≤ 2 ^ 416) (ha2 : |a2| ≤ 1024) (hb2 : |b2| ≤ 1024) (hw2 : |w2| ≤ 2 ^ 414) (hd2 : |d2| ≤ 2 ^ 416) (he2 : |e2| ≤ 2 ^ 416) (ha3 : |a3| ≤ 1024) (hb3 : |b3| ≤ 1024) (hw3 : |w3| ≤ 2 ^ 414) (hd3 : |d3| ≤ 2 ^ 416) (he3 : |e3| ≤ 2 ^ 416) (ha4 : |a4| ≤ 1024) (hb4 : |b4| ≤ 1024) (hw4 : |w4| ≤ 2 ^ 414) (hd4 : |d4| ≤ 2 ^ 416) (he4 : |e4| ≤ 2 ^ 416) :
    |FR a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4| ≤ 2 ^ 1297 := by
  have dd : ∀ {d e d' e' : ℤ}, |d| ≤ 2 ^ 416 → |e| ≤ 2 ^ 416 → |d'| ≤ 2 ^ 416 → |e'| ≤ 2 ^ 416 → |d * e' + d' * e| ≤ 2 ^ 833 := by
    intro d e d' e' h1 h2 h3 h4
    have p := abs_le.mp (abs_mul_le h1 h4)
    have q := abs_le.mp (abs_mul_le h3 h2)
    rw [abs_le]
    constructor <;> linarith [p.1, p.2, q.1, q.2]
  have p01 := abs_le.mp (abs_mul_le (dd hd0 he0 hd1 he1) (abs_mul_le (MR_bound ha0 hb0 ha1 hb1) (TR_bound ha2 hb2 ha3 hb3 ha4 hb4 hw2 hw3 hw4)))
  have p02 := abs_le.mp (abs_mul_le (dd hd0 he0 hd2 he2) (abs_mul_le (MR_bound ha0 hb0 ha2 hb2) (TR_bound ha1 hb1 ha3 hb3 ha4 hb4 hw1 hw3 hw4)))
  have p03 := abs_le.mp (abs_mul_le (dd hd0 he0 hd3 he3) (abs_mul_le (MR_bound ha0 hb0 ha3 hb3) (TR_bound ha1 hb1 ha2 hb2 ha4 hb4 hw1 hw2 hw4)))
  have p04 := abs_le.mp (abs_mul_le (dd hd0 he0 hd4 he4) (abs_mul_le (MR_bound ha0 hb0 ha4 hb4) (TR_bound ha1 hb1 ha2 hb2 ha3 hb3 hw1 hw2 hw3)))
  have p12 := abs_le.mp (abs_mul_le (dd hd1 he1 hd2 he2) (abs_mul_le (MR_bound ha1 hb1 ha2 hb2) (TR_bound ha0 hb0 ha3 hb3 ha4 hb4 hw0 hw3 hw4)))
  have p13 := abs_le.mp (abs_mul_le (dd hd1 he1 hd3 he3) (abs_mul_le (MR_bound ha1 hb1 ha3 hb3) (TR_bound ha0 hb0 ha2 hb2 ha4 hb4 hw0 hw2 hw4)))
  have p14 := abs_le.mp (abs_mul_le (dd hd1 he1 hd4 he4) (abs_mul_le (MR_bound ha1 hb1 ha4 hb4) (TR_bound ha0 hb0 ha2 hb2 ha3 hb3 hw0 hw2 hw3)))
  have p23 := abs_le.mp (abs_mul_le (dd hd2 he2 hd3 he3) (abs_mul_le (MR_bound ha2 hb2 ha3 hb3) (TR_bound ha0 hb0 ha1 hb1 ha4 hb4 hw0 hw1 hw4)))
  have p24 := abs_le.mp (abs_mul_le (dd hd2 he2 hd4 he4) (abs_mul_le (MR_bound ha2 hb2 ha4 hb4) (TR_bound ha0 hb0 ha1 hb1 ha3 hb3 hw0 hw1 hw3)))
  have p34 := abs_le.mp (abs_mul_le (dd hd3 he3 hd4 he4) (abs_mul_le (MR_bound ha3 hb3 ha4 hb4) (TR_bound ha0 hb0 ha1 hb1 ha2 hb2 hw0 hw1 hw2)))
  rw [FR, abs_le]
  constructor <;> linarith [p01.1, p01.2, p02.1, p02.2, p03.1, p03.2, p04.1, p04.2, p12.1, p12.2, p13.1, p13.2, p14.1, p14.2, p23.1, p23.2, p24.1, p24.2, p34.1, p34.2]

/-- A minor and its test. The sign `e` is `1` or `-1`. -/
theorem minor_sound {x : ℕ} {e a0 b0 w0 d0 f0 g0 a1 b1 w1 d1 f1 g1 a2 b2 w2 d2 f2 g2 a3 b3 w3 d3 f3 g3 a4 b4 w4 d4 f4 g4 : ℤ} {D0 D1 D2 D3 D4 : ZMod nN} (he : e = 1 ∨ e = -1)
    (ha0 : |a0| ≤ 1024) (hb0 : |b0| ≤ 1024) (hw0 : |w0| ≤ 2 ^ 414) (hd0 : |d0| ≤ 2 ^ 416) (hf0 : |f0| ≤ 2 ^ 416) (hg0 : |g0| ≤ 2 ^ 416) (hD0 : D0 = ((d0 + f0 * bX + g0 * bX ^ 3 : ℤ) : ZMod nN)) (ha1 : |a1| ≤ 1024) (hb1 : |b1| ≤ 1024) (hw1 : |w1| ≤ 2 ^ 414) (hd1 : |d1| ≤ 2 ^ 416) (hf1 : |f1| ≤ 2 ^ 416) (hg1 : |g1| ≤ 2 ^ 416) (hD1 : D1 = ((d1 + f1 * bX + g1 * bX ^ 3 : ℤ) : ZMod nN)) (ha2 : |a2| ≤ 1024) (hb2 : |b2| ≤ 1024) (hw2 : |w2| ≤ 2 ^ 414) (hd2 : |d2| ≤ 2 ^ 416) (hf2 : |f2| ≤ 2 ^ 416) (hg2 : |g2| ≤ 2 ^ 416) (hD2 : D2 = ((d2 + f2 * bX + g2 * bX ^ 3 : ℤ) : ZMod nN)) (ha3 : |a3| ≤ 1024) (hb3 : |b3| ≤ 1024) (hw3 : |w3| ≤ 2 ^ 414) (hd3 : |d3| ≤ 2 ^ 416) (hf3 : |f3| ≤ 2 ^ 416) (hg3 : |g3| ≤ 2 ^ 416) (hD3 : D3 = ((d3 + f3 * bX + g3 * bX ^ 3 : ℤ) : ZMod nN)) (ha4 : |a4| ≤ 1024) (hb4 : |b4| ≤ 1024) (hw4 : |w4| ≤ 2 ^ 414) (hd4 : |d4| ≤ 2 ^ 416) (hf4 : |f4| ≤ 2 ^ 416) (hg4 : |g4| ≤ 2 ^ 416) (hD4 : D4 = ((d4 + f4 * bX + g4 * bX ^ 3 : ℤ) : ZMod nN))
    (hx : (x : ZMod nN) = e * FD (a0 : ZMod nN) b0 w0 D0 (a1 : ZMod nN) b1 w1 D1 (a2 : ZMod nN) b2 w2 D2 (a3 : ZMod nN) b3 w3 D3 (a4 : ZMod nN) b4 w4 D4) (h : tst x = true) :
    0 < e * FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 ∧ 0 < e * FR a0 b0 w0 f0 f0 a1 b1 w1 f1 f1 a2 b2 w2 f2 f2 a3 b3 w3 f3 f3 a4 b4 w4 f4 f4 ∧ 0 < e * FR a0 b0 w0 g0 g0 a1 b1 w1 g1 g1 a2 b2 w2 g2 g2 a3 b3 w3 g3 g3 a4 b4 w4 g4 g4 ∧
      0 < e * FR a0 b0 w0 d0 f0 a1 b1 w1 d1 f1 a2 b2 w2 d2 f2 a3 b3 w3 d3 f3 a4 b4 w4 d4 f4 ∧ 0 < e * FR a0 b0 w0 d0 g0 a1 b1 w1 d1 g1 a2 b2 w2 d2 g2 a3 b3 w3 d3 g3 a4 b4 w4 d4 g4 ∧ 0 < e * FR a0 b0 w0 f0 g0 a1 b1 w1 f1 g1 a2 b2 w2 f2 g2 a3 b3 w3 f3 g3 a4 b4 w4 f4 g4 := by
  have Bdd := FR_bound ha0 hb0 hw0 hd0 hd0 ha1 hb1 hw1 hd1 hd1 ha2 hb2 hw2 hd2 hd2 ha3 hb3 hw3 hd3 hd3 ha4 hb4 hw4 hd4 hd4
  have Bff := FR_bound ha0 hb0 hw0 hf0 hf0 ha1 hb1 hw1 hf1 hf1 ha2 hb2 hw2 hf2 hf2 ha3 hb3 hw3 hf3 hf3 ha4 hb4 hw4 hf4 hf4
  have Bgg := FR_bound ha0 hb0 hw0 hg0 hg0 ha1 hb1 hw1 hg1 hg1 ha2 hb2 hw2 hg2 hg2 ha3 hb3 hw3 hg3 hg3 ha4 hb4 hw4 hg4 hg4
  have Bdf := FR_bound ha0 hb0 hw0 hd0 hf0 ha1 hb1 hw1 hd1 hf1 ha2 hb2 hw2 hd2 hf2 ha3 hb3 hw3 hd3 hf3 ha4 hb4 hw4 hd4 hf4
  have Bdg := FR_bound ha0 hb0 hw0 hd0 hg0 ha1 hb1 hw1 hd1 hg1 ha2 hb2 hw2 hd2 hg2 ha3 hb3 hw3 hd3 hg3 ha4 hb4 hw4 hd4 hg4
  have Bfg := FR_bound ha0 hb0 hw0 hf0 hg0 ha1 hb1 hw1 hf1 hg1 ha2 hb2 hw2 hf2 hg2 ha3 hb3 hw3 hf3 hg3 ha4 hb4 hw4 hf4 hg4
  rw [FR_diag] at Bdd Bff Bgg ⊢
  rw [FR_diag, FR_diag]
  have hb : ∀ {k : ℤ}, |k| ≤ 2 ^ 1297 → |e * k| ≤ 2 ^ 1298 := by
    intro k hk
    rw [abs_mul, show |e| = 1 by rcases he with rfl | rfl <;> rfl]
    linarith
  have hb2 : ∀ {k : ℤ}, |2 * k| ≤ 2 ^ 1297 → |e * k| ≤ 2 ^ 1298 := by
    intro k hk
    refine hb (le_trans ?_ hk)
    rw [abs_mul, abs_two]
    linarith [abs_nonneg k]
  rw [hD0, hD1, hD2, hD3, hD4, ← cast_FD, FD_polar, ← Int.cast_mul] at hx
  obtain ⟨c0, c1, c2, c3, c4, c6⟩ := tst_sound (hx.trans (congrArg _ (by ring))) (hb2 Bdd) (hb Bdf) (hb2 Bff) (hb Bdg) (hb Bfg) (hb2 Bgg) h
  exact ⟨by linarith, by linarith, by linarith, c1, c3, c4⟩

theorem cast_lam (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 : ℕ) :
    ((lam (mE d0 d1 (mM a0 b1 a1 (nm1 * b0))) (mE d0 d2 (mM a0 b2 a2 (nm1 * b0))) (mE d0 d3 (mM a0 b3 a3 (nm1 * b0))) (mE d0 d4 (mM a0 b4 a4 (nm1 * b0))) (mE d1 d2 (mM a1 b2 a2 (nm1 * b1))) (mE d1 d3 (mM a1 b3 a3 (nm1 * b1))) (mE d1 d4 (mM a1 b4 a4 (nm1 * b1))) (mE d2 d3 (mM a2 b3 a3 (nm1 * b2))) (mE d2 d4 (mM a2 b4 a4 (nm1 * b2))) (mE d3 d4 (mM a3 b4 a4 (nm1 * b3))) (mT w2 (mM a3 b4 a4 (nm1 * b3)) (nm1 * w3) (mM a2 b4 a4 (nm1 * b2)) w4 (mM a2 b3 a3 (nm1 * b2))) (mT w1 (mM a3 b4 a4 (nm1 * b3)) (nm1 * w3) (mM a1 b4 a4 (nm1 * b1)) w4 (mM a1 b3 a3 (nm1 * b1))) (mT w1 (mM a2 b4 a4 (nm1 * b2)) (nm1 * w2) (mM a1 b4 a4 (nm1 * b1)) w4 (mM a1 b2 a2 (nm1 * b1))) (mT w1 (mM a2 b3 a3 (nm1 * b2)) (nm1 * w2) (mM a1 b3 a3 (nm1 * b1)) w3 (mM a1 b2 a2 (nm1 * b1))) (mT w0 (mM a3 b4 a4 (nm1 * b3)) (nm1 * w3) (mM a0 b4 a4 (nm1 * b0)) w4 (mM a0 b3 a3 (nm1 * b0))) (mT w0 (mM a2 b4 a4 (nm1 * b2)) (nm1 * w2) (mM a0 b4 a4 (nm1 * b0)) w4 (mM a0 b2 a2 (nm1 * b0))) (mT w0 (mM a2 b3 a3 (nm1 * b2)) (nm1 * w2) (mM a0 b3 a3 (nm1 * b0)) w3 (mM a0 b2 a2 (nm1 * b0))) (mT w0 (mM a1 b4 a4 (nm1 * b1)) (nm1 * w1) (mM a0 b4 a4 (nm1 * b0)) w4 (mM a0 b1 a1 (nm1 * b0))) (mT w0 (mM a1 b3 a3 (nm1 * b1)) (nm1 * w1) (mM a0 b3 a3 (nm1 * b0)) w3 (mM a0 b1 a1 (nm1 * b0))) (mT w0 (mM a1 b2 a2 (nm1 * b1)) (nm1 * w1) (mM a0 b2 a2 (nm1 * b0)) w2 (mM a0 b1 a1 (nm1 * b0))) : ℕ) : ZMod nN) =
      ((1 : ℤ) : ZMod nN) * FD (a0 : ZMod nN) b0 w0 d0 (a1 : ZMod nN) b1 w1 d1 (a2 : ZMod nN) b2 w2 d2 (a3 : ZMod nN) b3 w3 d3 (a4 : ZMod nN) b4 w4 d4 := by
  simp only [lam, cast_mod, mE, mT, mM, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, cast_nm1, FD, MR, TR]
  push_cast
  ring

theorem cast_lamN (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 : ℕ) :
    ((lamN (mE d0 d1 (mM a0 b1 a1 (nm1 * b0))) (mE d0 d2 (mM a0 b2 a2 (nm1 * b0))) (mE d0 d3 (mM a0 b3 a3 (nm1 * b0))) (mE d0 d4 (mM a0 b4 a4 (nm1 * b0))) (mE d1 d2 (mM a1 b2 a2 (nm1 * b1))) (mE d1 d3 (mM a1 b3 a3 (nm1 * b1))) (mE d1 d4 (mM a1 b4 a4 (nm1 * b1))) (mE d2 d3 (mM a2 b3 a3 (nm1 * b2))) (mE d2 d4 (mM a2 b4 a4 (nm1 * b2))) (mE d3 d4 (mM a3 b4 a4 (nm1 * b3))) (mT w2 (mM a3 b4 a4 (nm1 * b3)) (nm1 * w3) (mM a2 b4 a4 (nm1 * b2)) w4 (mM a2 b3 a3 (nm1 * b2))) (mT w1 (mM a3 b4 a4 (nm1 * b3)) (nm1 * w3) (mM a1 b4 a4 (nm1 * b1)) w4 (mM a1 b3 a3 (nm1 * b1))) (mT w1 (mM a2 b4 a4 (nm1 * b2)) (nm1 * w2) (mM a1 b4 a4 (nm1 * b1)) w4 (mM a1 b2 a2 (nm1 * b1))) (mT w1 (mM a2 b3 a3 (nm1 * b2)) (nm1 * w2) (mM a1 b3 a3 (nm1 * b1)) w3 (mM a1 b2 a2 (nm1 * b1))) (mT w0 (mM a3 b4 a4 (nm1 * b3)) (nm1 * w3) (mM a0 b4 a4 (nm1 * b0)) w4 (mM a0 b3 a3 (nm1 * b0))) (mT w0 (mM a2 b4 a4 (nm1 * b2)) (nm1 * w2) (mM a0 b4 a4 (nm1 * b0)) w4 (mM a0 b2 a2 (nm1 * b0))) (mT w0 (mM a2 b3 a3 (nm1 * b2)) (nm1 * w2) (mM a0 b3 a3 (nm1 * b0)) w3 (mM a0 b2 a2 (nm1 * b0))) (mT w0 (mM a1 b4 a4 (nm1 * b1)) (nm1 * w1) (mM a0 b4 a4 (nm1 * b0)) w4 (mM a0 b1 a1 (nm1 * b0))) (mT w0 (mM a1 b3 a3 (nm1 * b1)) (nm1 * w1) (mM a0 b3 a3 (nm1 * b0)) w3 (mM a0 b1 a1 (nm1 * b0))) (mT w0 (mM a1 b2 a2 (nm1 * b1)) (nm1 * w1) (mM a0 b2 a2 (nm1 * b0)) w2 (mM a0 b1 a1 (nm1 * b0))) : ℕ) : ZMod nN) =
      ((-1 : ℤ) : ZMod nN) * FD (a0 : ZMod nN) b0 w0 d0 (a1 : ZMod nN) b1 w1 d1 (a2 : ZMod nN) b2 w2 d2 (a3 : ZMod nN) b3 w3 d3 (a4 : ZMod nN) b4 w4 d4 := by
  simp only [lamN, cast_mod, mE, mT, mM, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, cast_nm1, FD, MR, TR]
  push_cast
  ring

theorem det6_sound {a0 b0 w0 d0 e0 f0 a1 b1 w1 d1 e1 f1 a2 b2 w2 d2 e2 f2 a3 b3 w3 d3 e3 f3 a4 b4 w4 d4 e4 f4 a5 b5 w5 d5 e5 f5 : ℤ} {A0 B0 W0 D0 A1 B1 W1 D1 A2 B2 W2 D2 A3 B3 W3 D3 A4 B4 W4 D4 A5 B5 W5 D5 : ℕ}
    (ha0 : |a0| ≤ 1024) (hb0 : |b0| ≤ 1024) (hw0 : |w0| ≤ 2 ^ 414) (hd0 : |d0| ≤ 2 ^ 416) (he0 : |e0| ≤ 2 ^ 416) (hf0 : |f0| ≤ 2 ^ 416)
    (ha1 : |a1| ≤ 1024) (hb1 : |b1| ≤ 1024) (hw1 : |w1| ≤ 2 ^ 414) (hd1 : |d1| ≤ 2 ^ 416) (he1 : |e1| ≤ 2 ^ 416) (hf1 : |f1| ≤ 2 ^ 416)
    (ha2 : |a2| ≤ 1024) (hb2 : |b2| ≤ 1024) (hw2 : |w2| ≤ 2 ^ 414) (hd2 : |d2| ≤ 2 ^ 416) (he2 : |e2| ≤ 2 ^ 416) (hf2 : |f2| ≤ 2 ^ 416)
    (ha3 : |a3| ≤ 1024) (hb3 : |b3| ≤ 1024) (hw3 : |w3| ≤ 2 ^ 414) (hd3 : |d3| ≤ 2 ^ 416) (he3 : |e3| ≤ 2 ^ 416) (hf3 : |f3| ≤ 2 ^ 416)
    (ha4 : |a4| ≤ 1024) (hb4 : |b4| ≤ 1024) (hw4 : |w4| ≤ 2 ^ 414) (hd4 : |d4| ≤ 2 ^ 416) (he4 : |e4| ≤ 2 ^ 416) (hf4 : |f4| ≤ 2 ^ 416)
    (ha5 : |a5| ≤ 1024) (hb5 : |b5| ≤ 1024) (hw5 : |w5| ≤ 2 ^ 414) (hd5 : |d5| ≤ 2 ^ 416) (he5 : |e5| ≤ 2 ^ 416) (hf5 : |f5| ≤ 2 ^ 416)
    (hA0 : (A0 : ZMod nN) = a0) (hB0 : (B0 : ZMod nN) = b0) (hW0 : (W0 : ZMod nN) = w0) (hD0 : (D0 : ZMod nN) = ((d0 + e0 * bX + f0 * bX ^ 3 : ℤ) : ZMod nN))
    (hA1 : (A1 : ZMod nN) = a1) (hB1 : (B1 : ZMod nN) = b1) (hW1 : (W1 : ZMod nN) = w1) (hD1 : (D1 : ZMod nN) = ((d1 + e1 * bX + f1 * bX ^ 3 : ℤ) : ZMod nN))
    (hA2 : (A2 : ZMod nN) = a2) (hB2 : (B2 : ZMod nN) = b2) (hW2 : (W2 : ZMod nN) = w2) (hD2 : (D2 : ZMod nN) = ((d2 + e2 * bX + f2 * bX ^ 3 : ℤ) : ZMod nN))
    (hA3 : (A3 : ZMod nN) = a3) (hB3 : (B3 : ZMod nN) = b3) (hW3 : (W3 : ZMod nN) = w3) (hD3 : (D3 : ZMod nN) = ((d3 + e3 * bX + f3 * bX ^ 3 : ℤ) : ZMod nN))
    (hA4 : (A4 : ZMod nN) = a4) (hB4 : (B4 : ZMod nN) = b4) (hW4 : (W4 : ZMod nN) = w4) (hD4 : (D4 : ZMod nN) = ((d4 + e4 * bX + f4 * bX ^ 3 : ℤ) : ZMod nN))
    (hA5 : (A5 : ZMod nN) = a5) (hB5 : (B5 : ZMod nN) = b5) (hW5 : (W5 : ZMod nN) = w5) (hD5 : (D5 : ZMod nN) = ((d5 + e5 * bX + f5 * bX ^ 3 : ℤ) : ZMod nN))
    (h : det6 A0 (.mul nm1 B0) W0 D0 A1 B1 (.mul nm1 B1) W1 (.mul nm1 W1) D1 A2 B2 (.mul nm1 B2) W2 (.mul nm1 W2) D2 A3 B3 (.mul nm1 B3) W3 (.mul nm1 W3) D3 A4 B4 (.mul nm1 B4) W4 (.mul nm1 W4) D4 A5 B5 W5 D5 = true) :
    six a0 b0 w0 d0 e0 f0 a1 b1 w1 d1 e1 f1 a2 b2 w2 d2 e2 f2 a3 b3 w3 d3 e3 f3 a4 b4 w4 d4 e4 f4 a5 b5 w5 d5 e5 f5 := by
  simp only [det6, det6b, det6c, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have c0 := cast_lam A1 B1 W1 D1 A2 B2 W2 D2 A3 B3 W3 D3 A4 B4 W4 D4 A5 B5 W5 D5
  rw [hA1, hB1, hW1, hA2, hB2, hW2, hA3, hB3, hW3, hA4, hB4, hW4, hA5, hB5, hW5] at c0
  have q0 := minor_sound (by norm_num) ha1 hb1 hw1 hd1 he1 hf1 hD1 ha2 hb2 hw2 hd2 he2 hf2 hD2 ha3 hb3 hw3 hd3 he3 hf3 hD3 ha4 hb4 hw4 hd4 he4 hf4 hD4 ha5 hb5 hw5 hd5 he5 hf5 hD5 c0 h0
  have c1 := cast_lamN A0 B0 W0 D0 A2 B2 W2 D2 A3 B3 W3 D3 A4 B4 W4 D4 A5 B5 W5 D5
  rw [hA0, hB0, hW0, hA2, hB2, hW2, hA3, hB3, hW3, hA4, hB4, hW4, hA5, hB5, hW5] at c1
  have q1 := minor_sound (by norm_num) ha0 hb0 hw0 hd0 he0 hf0 hD0 ha2 hb2 hw2 hd2 he2 hf2 hD2 ha3 hb3 hw3 hd3 he3 hf3 hD3 ha4 hb4 hw4 hd4 he4 hf4 hD4 ha5 hb5 hw5 hd5 he5 hf5 hD5 c1 h1
  have c2 := cast_lam A0 B0 W0 D0 A1 B1 W1 D1 A3 B3 W3 D3 A4 B4 W4 D4 A5 B5 W5 D5
  rw [hA0, hB0, hW0, hA1, hB1, hW1, hA3, hB3, hW3, hA4, hB4, hW4, hA5, hB5, hW5] at c2
  have q2 := minor_sound (by norm_num) ha0 hb0 hw0 hd0 he0 hf0 hD0 ha1 hb1 hw1 hd1 he1 hf1 hD1 ha3 hb3 hw3 hd3 he3 hf3 hD3 ha4 hb4 hw4 hd4 he4 hf4 hD4 ha5 hb5 hw5 hd5 he5 hf5 hD5 c2 h2
  have c3 := cast_lamN A0 B0 W0 D0 A1 B1 W1 D1 A2 B2 W2 D2 A4 B4 W4 D4 A5 B5 W5 D5
  rw [hA0, hB0, hW0, hA1, hB1, hW1, hA2, hB2, hW2, hA4, hB4, hW4, hA5, hB5, hW5] at c3
  have q3 := minor_sound (by norm_num) ha0 hb0 hw0 hd0 he0 hf0 hD0 ha1 hb1 hw1 hd1 he1 hf1 hD1 ha2 hb2 hw2 hd2 he2 hf2 hD2 ha4 hb4 hw4 hd4 he4 hf4 hD4 ha5 hb5 hw5 hd5 he5 hf5 hD5 c3 h3
  have c4 := cast_lam A0 B0 W0 D0 A1 B1 W1 D1 A2 B2 W2 D2 A3 B3 W3 D3 A5 B5 W5 D5
  rw [hA0, hB0, hW0, hA1, hB1, hW1, hA2, hB2, hW2, hA3, hB3, hW3, hA5, hB5, hW5] at c4
  have q4 := minor_sound (by norm_num) ha0 hb0 hw0 hd0 he0 hf0 hD0 ha1 hb1 hw1 hd1 he1 hf1 hD1 ha2 hb2 hw2 hd2 he2 hf2 hD2 ha3 hb3 hw3 hd3 he3 hf3 hD3 ha5 hb5 hw5 hd5 he5 hf5 hD5 c4 h4
  have c5 := cast_lamN A0 B0 W0 D0 A1 B1 W1 D1 A2 B2 W2 D2 A3 B3 W3 D3 A4 B4 W4 D4
  rw [hA0, hB0, hW0, hA1, hB1, hW1, hA2, hB2, hW2, hA3, hB3, hW3, hA4, hB4, hW4] at c5
  have q5 := minor_sound (by norm_num) ha0 hb0 hw0 hd0 he0 hf0 hD0 ha1 hb1 hw1 hd1 he1 hf1 hD1 ha2 hb2 hw2 hd2 he2 hf2 hD2 ha3 hb3 hw3 hd3 he3 hf3 hD3 ha4 hb4 hw4 hd4 he4 hf4 hD4 c5 h5
  simp only [one_mul, neg_mul, Left.neg_pos_iff] at q0 q1 q2 q3 q4 q5
  exact ⟨q0, q1, q2, q3, q4, q5⟩

/-! #### Heights -/

/-- `B = 2 ^ 432`, the base for the heights. -/
abbrev bB : ℤ := 2 ^ (431 + 1)
/-- The modulus `2 ^ 18144`. -/
def nM : ℕ := Nat.pow 2 18144
/-- The modulus for the heights. -/
def zM : ℤ := (nM : ℤ)

/-- `B ^ (3 j)`, as a natural number for the kernel. -/
def pB (j : ℕ) : ℤ := ((2 ^ (1296 * j) : ℕ) : ℤ)
theorem pB_eq (j : ℕ) : pB j = bB ^ (3 * j) := by
  rw [pB, bB, ← pow_mul]
  push_cast
  congr 1
  omega

/-- The packed data belong to the points `P`. -/
def Tab.Ok (P : List V3) (T : Tab) : Prop :=
  P.length = 14 ∧
  (∀ i < 14, |(P.getD i (0, 0, 0)).1| ≤ 2 ^ 403 ∧ |(P.getD i (0, 0, 0)).2.1| ≤ 2 ^ 403 ∧ |(P.getD i (0, 0, 0)).2.2| ≤ 2 ^ 403) ∧
  (∀ i < 14,
    ((T.Z i : ℕ) : ℤ) ≡ ∑ j ∈ Finset.range 14, ((P.getD i (0, 0, 0)).2.2 - (P.getD j (0, 0, 0)).2.2) * pB j [ZMOD zM] ∧
    ((T.NZ i : ℕ) : ℤ) ≡ -∑ j ∈ Finset.range 14, ((P.getD i (0, 0, 0)).2.2 - (P.getD j (0, 0, 0)).2.2) * pB j [ZMOD zM] ∧
    ((T.Y i : ℕ) : ℤ) ≡ -2048 * (1 + bB + bB ^ 2) * ∑ j ∈ Finset.range 14, ((P.getD i (0, 0, 0)).2.1 - (P.getD j (0, 0, 0)).2.1) * pB j [ZMOD zM] ∧
    ((T.X i : ℕ) : ℤ) ≡ 2048 * (1 + bB + bB ^ 2) * ∑ j ∈ Finset.range 14, ((P.getD i (0, 0, 0)).1 - (P.getD j (0, 0, 0)).1) * pB j [ZMOD zM]) ∧
  ∀ i < 14,
    ((T.V0 i : ℕ) : ℤ) ≡ (P.getD i (0, 0, 0)).1 [ZMOD nN] ∧
    ((T.V1 i : ℕ) : ℤ) ≡ (P.getD i (0, 0, 0)).2.1 [ZMOD nN] ∧
    ((T.V2 i : ℕ) : ℤ) ≡ 2048 * (1 + bX + bX ^ 3) * (P.getD i (0, 0, 0)).2.2 [ZMOD nN]

/-- All facts about the constants, in one computation. -/
theorem consts : (∀ i < 14, ((nOff i : ℕ) : ℤ) ≡
      ∑ m ∈ Finset.range 42, (2 ^ 431 - 1 + if m / 3 = i then 1 else 0) * ((2 ^ (432 * m) : ℕ) : ℤ) [ZMOD zM]) ∧
    (∀ m < 42, nMsk.testBit ((431 + 1) * m + 431) = true) ∧ (∀ c < 3, nTop.testBit (432 * c + 431) = true) ∧
    ((nU : ℕ) : ℤ) ≡ -2048 * (1 + bB + bB ^ 2) [ZMOD zM] ∧ ((nP : ℕ) : ℤ) ≡ -2048 * (1 + bX + bX ^ 3) [ZMOD nN] ∧
    ((n1024 : ℕ) : ℤ) ≡ -1024 [ZMOD nN] ∧ ((h1024 : ℕ) : ℤ) ≡ -1024 [ZMOD zM] ∧ zM = bB ^ 42 := by decide +kernel

theorem nOff_eq (i : ℕ) (hi : i < 14) : ((nOff i : ℕ) : ℤ) ≡
    ∑ m ∈ Finset.range 42, (2 ^ 431 - 1 + if m / 3 = i then 1 else 0) * bB ^ m [ZMOD zM] := by
  have e : ∀ m : ℕ, bB ^ m = ((2 ^ (432 * m) : ℕ) : ℤ) := by
    intro m
    rw [bB, ← pow_mul]
    push_cast
    rfl
  simp only [e]
  exact consts.1 i hi
theorem nMsk_bit : ∀ m < 42, nMsk.testBit ((431 + 1) * m + 431) = true := consts.2.1
theorem nTop_bit : ∀ c < 3, nTop.testBit (432 * c + 431) = true := consts.2.2.1
theorem nU_eq : ((nU : ℕ) : ℤ) ≡ -2048 * (1 + bB + bB ^ 2) [ZMOD zM] := consts.2.2.2.1
theorem nP_eq : ((nP : ℕ) : ℤ) ≡ -2048 * (1 + bX + bX ^ 3) [ZMOD nN] := consts.2.2.2.2.1
theorem n1024_eq : ((n1024 : ℕ) : ℤ) ≡ -1024 [ZMOD nN] := consts.2.2.2.2.2.1
theorem h1024_eq : ((h1024 : ℕ) : ℤ) ≡ -1024 [ZMOD zM] := consts.2.2.2.2.2.2.1
theorem zM_eq : zM = bB ^ 42 := consts.2.2.2.2.2.2.2

theorem nA_eq (n : ℕ) : ((nA n : ℕ) : ℤ) ≡ ra n [ZMOD nN] := by
  have h : nA n = n >>> 15 % 2048 + n1024 := rfl
  rw [h, Nat.cast_add, ra, sub_eq_add_neg]
  exact n1024_eq.add_left _
theorem nB_eq (n : ℕ) : ((nB n : ℕ) : ℤ) ≡ rb n [ZMOD nN] := by
  have h : nB n = n >>> 4 % 2048 + n1024 := rfl
  rw [h, Nat.cast_add, rb, sub_eq_add_neg]
  exact n1024_eq.add_left _
theorem hA_eq (n : ℕ) : ((hA n : ℕ) : ℤ) ≡ ra n [ZMOD zM] := by
  have h : hA n = n >>> 15 % 2048 + h1024 := rfl
  rw [h, Nat.cast_add, ra, sub_eq_add_neg]
  exact h1024_eq.add_left _
theorem hB_eq (n : ℕ) : ((hB n : ℕ) : ℤ) ≡ rb n [ZMOD zM] := by
  have h : hB n = n >>> 4 % 2048 + h1024 := rfl
  rw [h, Nat.cast_add, rb, sub_eq_add_neg]
  exact h1024_eq.add_left _
theorem ra_bound (n : ℕ) : |ra n| ≤ 1024 := by
  rw [ra, abs_le]
  omega
theorem rb_bound (n : ℕ) : |rb n| ≤ 1024 := by
  rw [rb, abs_le]
  omega

theorem pU_eq (p q r : ℕ) : ((pU p q r : ℕ) : ℤ) ≡
    ((p : ℤ) - 2048) + ((q : ℤ) - 2048) * bB + ((r : ℤ) - 2048) * bB ^ 2 [ZMOD zM] := by
  have h : pU p q r = p + q <<< 432 + r <<< 864 + nU := rfl
  rw [h, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  push_cast
  refine (nU_eq.add_left _).trans (modEq_of_eq ?_)
  ring
set_option exponentiation.threshold 20000 in
theorem pP_eq (p q r : ℕ) : ((pP p q r : ℕ) : ℤ) ≡
    ((p : ℤ) - 2048) + ((q : ℤ) - 2048) * bX + ((r : ℤ) - 2048) * bX ^ 3 [ZMOD nN] := by
  have h : pP p q r = p + q <<< 1300 + r <<< 3900 + nP := rfl
  rw [h, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  push_cast
  refine (nP_eq.add_left _).trans (modEq_of_eq ?_)
  ring

/-- The corner with the packed coordinates `x`, `y`. -/
def cor (x y : ℕ) : V3 := ((x : ℤ) - 2048, (y : ℤ) - 2048, 2048)

/-- The height differences. -/
def hd (P : List V3) (a b : ℤ) (p q r : V3) (i j c : ℕ) : ℤ :=
  match c with
  | 0 => hgt a b p (P.getD i (0, 0, 0)) - hgt a b p (P.getD j (0, 0, 0))
  | 1 => hgt a b q (P.getD i (0, 0, 0)) - hgt a b q (P.getD j (0, 0, 0))
  | _ => hgt a b r (P.getD i (0, 0, 0)) - hgt a b r (P.getD j (0, 0, 0))

theorem hgt_bound {a b x y : ℤ} {v w : V3} (ha : |a| ≤ 1024) (hb : |b| ≤ 1024) (hx : |x| ≤ 2048) (hy : |y| ≤ 2048)
    (hv : |v.1| ≤ 2 ^ 403 ∧ |v.2.1| ≤ 2 ^ 403 ∧ |v.2.2| ≤ 2 ^ 403) (hw : |w.1| ≤ 2 ^ 403 ∧ |w.2.1| ≤ 2 ^ 403 ∧ |w.2.2| ≤ 2 ^ 403) :
    |hgt a b (x, y, 2048) v - hgt a b (x, y, 2048) w| ≤ 2 ^ 427 := by
  have sb : ∀ {s t : ℤ}, |s| ≤ 2 ^ 403 → |t| ≤ 2 ^ 403 → |s - t| ≤ 2 ^ 404 := by
    intro s t hs ht
    rw [abs_le] at *
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have h2 : |(2048 : ℤ)| ≤ 2048 := by norm_num
  have p1 := abs_le.mp (abs_mul_le ha (abs_mul_le hy (sb hv.2.2 hw.2.2)))
  have p2 := abs_le.mp (abs_mul_le ha (abs_mul_le h2 (sb hv.2.1 hw.2.1)))
  have p3 := abs_le.mp (abs_mul_le hb (abs_mul_le h2 (sb hv.1 hw.1)))
  have p4 := abs_le.mp (abs_mul_le hb (abs_mul_le hx (sb hv.2.2 hw.2.2)))
  have e : hgt a b (x, y, 2048) v - hgt a b (x, y, 2048) w = a * (y * (v.2.2 - w.2.2)) - a * (2048 * (v.2.1 - w.2.1)) +
      b * (2048 * (v.1 - w.1)) - b * (x * (v.2.2 - w.2.2)) := by
    simp only [hgt]; ring
  rw [e, abs_le]
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2]

/-- The packed heights are correct, for any base `B`. -/
theorem row_poly (P : List V3) (B a b px py qx qy rx ry : ℤ) (i : ℕ) (g : ℕ → ℤ) :
    a * ((py + qy * B + ry * B ^ 2) * (∑ j ∈ Finset.range 14, ((P.getD i (0, 0, 0)).2.2 - (P.getD j (0, 0, 0)).2.2) * B ^ (3 * j)) +
        -2048 * (1 + B + B ^ 2) * ∑ j ∈ Finset.range 14, ((P.getD i (0, 0, 0)).2.1 - (P.getD j (0, 0, 0)).2.1) * B ^ (3 * j)) +
      b * (2048 * (1 + B + B ^ 2) * (∑ j ∈ Finset.range 14, ((P.getD i (0, 0, 0)).1 - (P.getD j (0, 0, 0)).1) * B ^ (3 * j)) +
        (px + qx * B + rx * B ^ 2) * -∑ j ∈ Finset.range 14, ((P.getD i (0, 0, 0)).2.2 - (P.getD j (0, 0, 0)).2.2) * B ^ (3 * j)) +
      ∑ m ∈ Finset.range 42, g m * B ^ m =
    ∑ m ∈ Finset.range 42, (hd P a b (px, py, 2048) (qx, qy, 2048) (rx, ry, 2048) i (m / 3) (m % 3) + g m) * B ^ m := by
  simp only [add_mul _ _ (B ^ _), Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceDiv, Nat.reduceMod, hd, hgt]
  ring

theorem mod_nM {a b : ℕ} : ((a * b % nM : ℕ) : ℤ) ≡ (a : ℤ) * b [ZMOD zM] := by
  rw [zM, Int.natCast_emod, Nat.cast_mul]
  exact Int.mod_modEq _ _

/-- If the highest bit of a digit is set, then the vertex `j` is lower at the corner `c`. -/
theorem row_bit {P : List V3} {T : Tab} (hT : T.Ok P) {n i px py qx qy rx ry : ℕ} (hi : i < 14)
    (h1 : px ≤ 4096) (h2 : py ≤ 4096) (h3 : qx ≤ 4096) (h4 : qy ≤ 4096) (h5 : rx ≤ 4096) (h6 : ry ≤ 4096)
    {j c : ℕ} (hj : j < 14) (hc : c < 3) (hji : j ≠ i)
    (h : (rowT T (hA n) (hB n) i (pU px qx rx) (pU py qy ry)).testBit ((431 + 1) * (3 * j + c) + 431) = true) :
    0 < hd P (ra n) (rb n) (cor px py) (cor qx qy) (cor rx ry) i j c := by
  obtain ⟨-, hP, hT, -⟩ := hT
  obtain ⟨tZ, tN, tY, tX⟩ := hT i hi
  simp only [pB_eq] at tZ tN tY tX
  have kA := hA_eq n
  have kB := hB_eq n
  have e : rowT T (hA n) (hB n) i (pU px qx rx) (pU py qy ry) =
    hA n * (pU py qy ry * T.Z i % nM + T.Y i) +
      hB n * (T.X i + pU px qx rx * T.NZ i % nM) + nOff i := rfl
  have key := ((kA.mul ((mod_nM.trans ((pU_eq py qy ry).mul tZ)).add tY)).add (kB.mul (tX.add (mod_nM.trans ((pU_eq px qx rx).mul tN))))).add (nOff_eq i hi)
  rw [row_poly] at key
  have bd : ∀ m < 42, |hd P (ra n) (rb n) (cor px py) (cor qx qy) (cor rx ry) i (m / 3) (m % 3)| ≤ 2 ^ 427 := by
    intro m hm
    have hm' : m / 3 < 14 := by omega
    have cb : ∀ x : ℕ, x ≤ 4096 → |(x : ℤ) - 2048| ≤ 2048 := by
      intro x hx
      rw [abs_le]
      omega
    have : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize m % 3 = c at *
    interval_cases c
    · exact hgt_bound (ra_bound n) (rb_bound n) (cb _ h1) (cb _ h2) (hP i hi) (hP _ hm')
    · exact hgt_bound (ra_bound n) (rb_bound n) (cb _ h3) (cb _ h4) (hP i hi) (hP _ hm')
    · exact hgt_bound (ra_bound n) (rb_bound n) (cb _ h5) (cb _ h6) (hP i hi) (hP _ hm')
  have hd := digit (s := 431) (n := 42) (z := fun m => hd P (ra n) (rb n) (cor px py) (cor qx qy) (cor rx ry) i (m / 3) (m % 3) +
    (2 ^ 431 - 1 + if m / 3 = i then 1 else 0)) ?_ ?_ (by rw [e, ← zM_eq, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add]; exact key) (show 3 * j + c < 42 by omega) h
  · have d1 : (3 * j + c) / 3 = j := by omega
    have d2 : (3 * j + c) % 3 = c := by omega
    simp only [d1, d2, hji, ite_false] at hd
    omega
  · intro m hm
    have := abs_le.mp (bd m hm)
    split_ifs <;> omega
  · intro m hm
    have := abs_le.mp (bd m hm)
    split_ifs <;> omega

theorem below_of_bits {P : List V3} {a b : ℤ} {p q r : V3} {i j : ℕ} (h : ∀ c < 3, 0 < hd P a b p q r i j c) :
    below a b p q r (P.getD j (0, 0, 0)) (P.getD i (0, 0, 0)) := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  simp only [hd] at h0 h1 h2
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem rowOk_sound {P : List V3} {T : Tab} (hT : T.Ok P) {fs : List ℕ} {n px py qx qy rx ry : ℕ}
    (h1 : px ≤ 4096) (h2 : py ≤ 4096) (h3 : qx ≤ 4096) (h4 : qy ≤ 4096) (h5 : rx ≤ 4096) (h6 : ry ≤ 4096)
    (h : rowOk T fs (pU px qx rx) (pU py qy ry) n = true) :
    n % 16 < 14 ∧ OkRow P fs (cor px py) (cor qx qy) (cor rx ry) n := by
  simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h7, h⟩ := h
  have hi : n % 16 < 14 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h7)
  refine ⟨hi, ?_⟩
  rcases h with h | h
  · have hl := hT.1
    refine Or.inr ⟨⟨hl ▸ hi, hl ▸ hi⟩, fun k hk => ?_⟩
    rw [hl] at hk
    by_cases hki : k = n % 16
    · exact Or.inl (Or.inl (Or.inl hki))
    · exact Or.inr (below_of_bits fun c hc => row_bit hT hi h1 h2 h3 h4 h5 h6 hk hc hki
        (testBit_of_land h (nMsk_bit _ (by omega))))
  · exact Or.inl (mem_of_nmem h)

theorem splitOk_sound {P : List V3} {T : Tab} (hT : T.Ok P) {m n px py qx qy rx ry : ℕ}
    (h1 : px ≤ 4096) (h2 : py ≤ 4096) (h3 : qx ≤ 4096) (h4 : qy ≤ 4096) (h5 : rx ≤ 4096) (h6 : ry ≤ 4096)
    (h : splitOk T m n (pU px qx rx) (pU py qy ry) = true) :
    ra m = ra n ∧ rb m = rb n ∧ Extr P (cor px py) (cor qx qy) (cor rx ry) (ra m) (rb m) (m % 16) (n % 16) := by
  simp only [splitOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h7⟩, h8⟩, h⟩ := h
  have e : m / 16 = n / 16 := Nat.eq_of_beq_eq_true h0
  have hi : m % 16 < 14 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h7)
  have hj : n % 16 < 14 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h8)
  have hl := hT.1
  refine ⟨?_, ?_, ⟨hl ▸ hi, hl ▸ hj⟩, fun k hk => ?_⟩
  · simp only [ra, Nat.shiftRight_eq_div_pow]
    omega
  · simp only [rb, Nat.shiftRight_eq_div_pow]
    omega
  rw [hl] at hk
  have hb : blk (rowT T (hA m) (hB m) (nI m) (pU px qx rx) (pU py qy ry))
      (rowT T (hA m) (hB m) (nI n) (pU px qx rx) (pU py qy ry)) (1296 * k) = true := by
    simp only [blks, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩, b9⟩, b10⟩, b11⟩, b12⟩, b13⟩ := h
    interval_cases k
    exacts [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]
  have bit : ∀ {t c : ℕ}, c < 3 → Nat.beq (Nat.land (Nat.shiftRight t (1296 * k)) nTop) nTop = true →
      t.testBit ((431 + 1) * (3 * k + c) + 431) = true := by
    intro t c hc ht
    have := testBit_of_land ht (nTop_bit c hc)
    rw [show Nat.shiftRight t (1296 * k) = t >>> (1296 * k) from rfl, Nat.testBit_shiftRight] at this
    rw [show (431 + 1) * (3 * k + c) + 431 = 1296 * k + (432 * c + 431) by ring]
    exact this
  by_cases hki : k = m % 16
  · exact Or.inl (Or.inl (Or.inl hki))
  by_cases hkj : k = n % 16
  · exact Or.inl (Or.inl (Or.inr hkj))
  simp only [blk, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact Or.inl (Or.inr (below_of_bits fun c hc => row_bit hT hi h1 h2 h3 h4 h5 h6 hk hc hki (bit hc hb)))
  · exact Or.inr (below_of_bits fun c hc => row_bit hT hj h1 h2 h3 h4 h5 h6 hk hc hkj (bit hc hb))

theorem wt_bound {n : ℕ} {v : V3} (hv : |v.1| ≤ 2 ^ 403 ∧ |v.2.1| ≤ 2 ^ 403 ∧ |v.2.2| ≤ 2 ^ 403) : |wt n v| ≤ 2 ^ 414 := by
  have p := abs_le.mp (abs_mul_le (ra_bound n) hv.1)
  have q := abs_le.mp (abs_mul_le (rb_bound n) hv.2.1)
  rw [wt, abs_le]
  constructor <;> linarith [p.1, p.2, q.1, q.2]

theorem dt_bound {x y : ℕ} {v : V3} (hx : x ≤ 4096) (hy : y ≤ 4096)
    (hv : |v.1| ≤ 2 ^ 403 ∧ |v.2.1| ≤ 2 ^ 403 ∧ |v.2.2| ≤ 2 ^ 403) : |dt (cor x y) v| ≤ 2 ^ 416 := by
  have cb : ∀ x : ℕ, x ≤ 4096 → |(x : ℤ) - 2048| ≤ 2048 := by
    intro x hx
    rw [abs_le]
    omega
  have p := abs_le.mp (abs_mul_le (cb x hx) hv.1)
  have q := abs_le.mp (abs_mul_le (cb y hy) hv.2.1)
  have r := abs_le.mp hv.2.2
  simp only [dt, cor]
  rw [abs_le]
  constructor <;> linarith [p.1, p.2, q.1, q.2, r.1, r.2]

theorem zcast {x : ℕ} {y : ℤ} (h : (x : ℤ) ≡ y [ZMOD nN]) : (x : ZMod nN) = (y : ZMod nN) := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast] at h
  exact h

theorem nW_eq {P : List V3} {T : Tab} (hT : T.Ok P) {n : ℕ} (hi : n % 16 < 14) :
    ((nW T (nA n) (nB n) (nI n) : ℕ) : ℤ) ≡ wt n (rv P n) [ZMOD nN] := by
  obtain ⟨t0, t1, -⟩ := hT.2.2.2 _ hi
  have e : nW T (nA n) (nB n) (nI n) = nA n * T.V0 (n % 16) + nB n * T.V1 (n % 16) := rfl
  rw [e]
  push_cast
  exact ((nA_eq n).mul t0).add ((nB_eq n).mul t1)

theorem nD_eq {P : List V3} {T : Tab} (hT : T.Ok P) {n px py qx qy rx ry : ℕ} (hi : n % 16 < 14) :
    ((nD T (pP px qx rx) (pP py qy ry) (nI n) : ℕ) : ℤ) ≡
      dt (cor px py) (rv P n) + dt (cor qx qy) (rv P n) * bX + dt (cor rx ry) (rv P n) * bX ^ 3 [ZMOD nN] := by
  obtain ⟨t0, t1, t2⟩ := hT.2.2.2 _ hi
  have e : nD T (pP px qx rx) (pP py qy ry) (nI n) = pP px qx rx * T.V0 (n % 16) +
    pP py qy ry * T.V1 (n % 16) + T.V2 (n % 16) := rfl
  rw [e]
  push_cast
  refine ((((pP_eq px qx rx).mul t0).add ((pP_eq py qy ry).mul t1)).add t2).trans (modEq_of_eq ?_)
  simp only [dt, cor, rv]
  ring

theorem leaf_sound {P : List V3} {T : Tab} (hT : T.Ok P) {fs : List ℕ} {n px py qx qy rx ry : ℕ}
    (h1 : px ≤ 4096) (h2 : py ≤ 4096) (h3 : qx ≤ 4096) (h4 : qy ≤ 4096) (h5 : rx ≤ 4096) (h6 : ry ≤ 4096)
    (h : leafOk T n fs px py qx qy rx ry = true) : Good P fs (cor px py) (cor qx qy) (cor rx ry) := by
  unfold leafOk at h
  generalize rw6 n 0 = r0 at h
  generalize rw6 n 26 = r1 at h
  generalize rw6 n 52 = r2 at h
  generalize rw6 n 78 = r3 at h
  generalize rw6 n 104 = r4 at h
  generalize rw6 n 130 = r5 at h
  simp only [leaf2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, h⟩ := h
  obtain ⟨i0, k0⟩ := rowOk_sound hT h1 h2 h3 h4 h5 h6 g0
  obtain ⟨i1, k1⟩ := rowOk_sound hT h1 h2 h3 h4 h5 h6 g1
  obtain ⟨i2, k2⟩ := rowOk_sound hT h1 h2 h3 h4 h5 h6 g2
  obtain ⟨i3, k3⟩ := rowOk_sound hT h1 h2 h3 h4 h5 h6 g3
  obtain ⟨i4, k4⟩ := rowOk_sound hT h1 h2 h3 h4 h5 h6 g4
  obtain ⟨i5, k5⟩ := rowOk_sound hT h1 h2 h3 h4 h5 h6 g5
  refine good_leaf k0 k1 k2 k3 k4 k5 (det6_sound
    (ra_bound r0) (rb_bound r0) (wt_bound (hT.2.1 _ i0)) (dt_bound h1 h2 (hT.2.1 _ i0)) (dt_bound h3 h4 (hT.2.1 _ i0)) (dt_bound h5 h6 (hT.2.1 _ i0))
    (ra_bound r1) (rb_bound r1) (wt_bound (hT.2.1 _ i1)) (dt_bound h1 h2 (hT.2.1 _ i1)) (dt_bound h3 h4 (hT.2.1 _ i1)) (dt_bound h5 h6 (hT.2.1 _ i1))
    (ra_bound r2) (rb_bound r2) (wt_bound (hT.2.1 _ i2)) (dt_bound h1 h2 (hT.2.1 _ i2)) (dt_bound h3 h4 (hT.2.1 _ i2)) (dt_bound h5 h6 (hT.2.1 _ i2))
    (ra_bound r3) (rb_bound r3) (wt_bound (hT.2.1 _ i3)) (dt_bound h1 h2 (hT.2.1 _ i3)) (dt_bound h3 h4 (hT.2.1 _ i3)) (dt_bound h5 h6 (hT.2.1 _ i3))
    (ra_bound r4) (rb_bound r4) (wt_bound (hT.2.1 _ i4)) (dt_bound h1 h2 (hT.2.1 _ i4)) (dt_bound h3 h4 (hT.2.1 _ i4)) (dt_bound h5 h6 (hT.2.1 _ i4))
    (ra_bound r5) (rb_bound r5) (wt_bound (hT.2.1 _ i5)) (dt_bound h1 h2 (hT.2.1 _ i5)) (dt_bound h3 h4 (hT.2.1 _ i5)) (dt_bound h5 h6 (hT.2.1 _ i5))
    (zcast (nA_eq r0)) (zcast (nB_eq r0)) (zcast (nW_eq hT i0)) (zcast (nD_eq hT i0))
    (zcast (nA_eq r1)) (zcast (nB_eq r1)) (zcast (nW_eq hT i1)) (zcast (nD_eq hT i1))
    (zcast (nA_eq r2)) (zcast (nB_eq r2)) (zcast (nW_eq hT i2)) (zcast (nD_eq hT i2))
    (zcast (nA_eq r3)) (zcast (nB_eq r3)) (zcast (nW_eq hT i3)) (zcast (nD_eq hT i3))
    (zcast (nA_eq r4)) (zcast (nB_eq r4)) (zcast (nW_eq hT i4)) (zcast (nD_eq hT i4))
    (zcast (nA_eq r5)) (zcast (nB_eq r5)) (zcast (nW_eq hT i5)) (zcast (nD_eq hT i5))
    h)

theorem nmid_le {x y : ℕ} (hx : x ≤ 4096) (hy : y ≤ 4096) : nmid x y ≤ 4096 := by
  have : nmid x y = (x + y) / 2 := rfl
  omega

theorem isMid_nmid {x y x' y' : ℕ} (h : even2 x x' = true) (h' : even2 y y' = true) :
    isMid (cor (nmid x x') (nmid y y')) (cor x y) (cor x' y') = true := by
  have e : (x + x') % 2 = 0 := Nat.eq_of_beq_eq_true h
  have e' : (y + y') % 2 = 0 := Nat.eq_of_beq_eq_true h'
  have g : nmid x x' = (x + x') / 2 := rfl
  have g' : nmid y y' = (y + y') / 2 := rfl
  have k : (nmid x x' : ℤ) + nmid x x' = x + x' := by omega
  have k' : (nmid y y' : ℤ) + nmid y y' = y + y' := by omega
  simp only [isMid, cor, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, trivial⟩
  · exact decide_eq_true (by linear_combination k)
  · exact decide_eq_true (by linear_combination k')

theorem check_sound {P : List V3} {T : Tab} (hT : T.Ok P) : ∀ (t : Cov) (fs : List ℕ) (px py qx qy rx ry : ℕ),
    px ≤ 4096 → py ≤ 4096 → qx ≤ 4096 → qy ≤ 4096 → rx ≤ 4096 → ry ≤ 4096 →
    check T t fs px py qx qy rx ry = true → Good P fs (cor px py) (cor qx qy) (cor rx ry) := by
  intro t
  induction t with
  | L n => exact fun fs px py qx qy rx ry h1 h2 h3 h4 h5 h6 h => leaf_sound hT h1 h2 h3 h4 h5 h6 h
  | B0 c d ihc ihd =>
    intro fs px py qx qy rx ry h1 h2 h3 h4 h5 h6 h
    have h' : (even2 qx rx && even2 qy ry && check T c fs px py qx qy (nmid qx rx) (nmid qy ry) &&
      check T d fs px py (nmid qx rx) (nmid qy ry) rx ry) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h'
    have m1 := nmid_le h3 h5
    have m2 := nmid_le h4 h6
    exact Good.bisect (isMid_nmid a b) (ihc _ _ _ _ _ _ _ h1 h2 h3 h4 m1 m2 c) (ihd _ _ _ _ _ _ _ h1 h2 m1 m2 h5 h6 d)
  | B1 c d ihc ihd =>
    intro fs px py qx qy rx ry h1 h2 h3 h4 h5 h6 h
    have h' : (even2 rx px && even2 ry py && check T c fs qx qy rx ry (nmid rx px) (nmid ry py) &&
      check T d fs qx qy (nmid rx px) (nmid ry py) px py) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h'
    have m1 := nmid_le h5 h1
    have m2 := nmid_le h6 h2
    exact (Good.bisect (isMid_nmid a b) (ihc _ _ _ _ _ _ _ h3 h4 h5 h6 m1 m2 c) (ihd _ _ _ _ _ _ _ h3 h4 m1 m2 h1 h2 d)).rot
  | B2 c d ihc ihd =>
    intro fs px py qx qy rx ry h1 h2 h3 h4 h5 h6 h
    have h' : (even2 px qx && even2 py qy && check T c fs rx ry px py (nmid px qx) (nmid py qy) &&
      check T d fs rx ry (nmid px qx) (nmid py qy) qx qy) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h'
    have m1 := nmid_le h1 h3
    have m2 := nmid_le h2 h4
    exact (Good.bisect (isMid_nmid a b) (ihc _ _ _ _ _ _ _ h5 h6 h1 h2 m1 m2 c) (ihd _ _ _ _ _ _ _ h5 h6 m1 m2 h3 h4 d)).rot.rot
  | S m n c d ihc ihd =>
    intro fs px py qx qy rx ry h1 h2 h3 h4 h5 h6 h
    have h' : (splitOk T m n (pU px qx rx) (pU py qy ry) && check T c (m :: fs) px py qx qy rx ry &&
      check T d (n :: fs) px py qx qy rx ry) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨s, c⟩, d⟩ := h'
    obtain ⟨ea, eb, he⟩ := splitOk_sound hT h1 h2 h3 h4 h5 h6 s
    exact good_split ea eb he (ihc _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 c) (ihd _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 d)

/-- The interface for the files with the covers. -/
theorem good_of_check {P : List V3} {T : Tab} (hT : T.Ok P) (t : Cov) {p q r : V3} (px py qx qy rx ry : ℕ)
    (h : check T t [] px py qx qy rx ry = true)
    (hb : px ≤ 4096 ∧ py ≤ 4096 ∧ qx ≤ 4096 ∧ qy ≤ 4096 ∧ rx ≤ 4096 ∧ ry ≤ 4096)
    (hp : cor px py = p) (hq : cor qx qy = q) (hr : cor rx ry = r) : Good P [] p q r := by
  subst hp hq hr
  exact check_sound hT t _ _ _ _ _ _ _ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 h

end MinimalityExtra.WideCover
