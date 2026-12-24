module

public import MinimalityExtra.ViewCertificate
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Covers of the views by certificates: the test for the kernel

A tree `Cov` of certificates (`MinimalityExtra.ViewCertificate`) covers a triangle of views. It bisects triangles, and it may split into
the two cases which of two vertices moves inward, for directions in which both can be extreme.

The kernel has fast arithmetic for natural numbers only, and the cost of an operation hardly depends on the
size of the numbers. So the test packs many integers into one natural number, as digits in base
`2 ^ 36` or `2 ^ 120`, modulo a power of the base. All 21 height differences of a direction (seven vertices, three corners)
are one number, and so are the six polar coefficients of a minor. After an offset is added, the signs of all digits
are read off with one bitwise `and`.

This file imports only Mathlib and `MinimalityExtra.ViewCertificate`. So the files with the covers are not
rebuilt when other files change.
-/

@[expose] public section

namespace MinimalityExtra.ViewCover

/-! ### The test, with natural numbers only -/

/-- A tree of certificates: a leaf with six rows of 25 bits each, a bisection of one of the three edges, or a case split. -/
inductive Cov
  | L (n : ℕ)
  | B0 (l r : Cov)
  | B1 (l r : Cov)
  | B2 (l r : Cov)
  | S (m n : ℕ) (l r : Cov)

/-- Packed data of the points `v`. Field number `i` of `Z` starts at bit `756 i` and has the digits
`(v i - v j)₂` at place `3 j`, in base `2 ^ 36`; `NZ` is its negative, and `Y`, `X` have the digits
`-2048 (v i - v j)₁`, `2048 (v i - v j)₀` at the places `3 j`, `3 j + 1`, `3 j + 2`. Field number `i` of `V0`, `V1`, `V2`
starts at bit `840 i` and is `(v i)₀`, `(v i)₁`, `2048 (1 + 2 ^ 120 + 2 ^ 360) (v i)₂`. -/
structure Tab where
  (Z NZ Y X V0 V1 V2 : ℕ)

/-- The modulus `2 ^ 840`. -/
def nN : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- `-1` modulo `2 ^ 840`. -/
def nm1 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
/-- `-1024` modulo `2 ^ 840`. -/
def n1024 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00
/-- `-2048 (1 + 2 ^ 36 + 2 ^ 72)` modulo `2 ^ 756`. -/
def nU : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7ffffffff800
/-- `-2048 (1 + 2 ^ 120 + 2 ^ 360)` modulo `2 ^ 840`. -/
def nP : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff800
/-- The offsets for the heights: `2 ^ 35 - 1` for each digit, and `2 ^ 35` for the vertex itself. -/
def nOff : ℕ := 0x8000000008000000008000000007ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff8000000008000000008000000007ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff8000000008000000008000000007ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff8000000008000000008000000007ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff8000000008000000008000000007ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff8000000008000000008000000007ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff7ffffffff800000000800000000800000000
/-- The highest bits of all 21 digits. -/
def nMsk : ℕ := 0x800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000800000000
/-- The highest bits of the first three digits. -/
def nTop : ℕ := 0x800000000800000000800000000
/-- The offset `2 ^ 119 - 1` for each of the seven digits of a minor. -/
def nOff2 : ℕ := 0x7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff
/-- The highest bits of the digits 0, 1, 2, 3, 4, 6. -/
def nMsk2 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000

def mM (a b' a' c : ℕ) : ℕ := .add (.mul a b') (.mul a' c)
def mT (w0 m12 x1 m02 w2 m01 : ℕ) : ℕ := .add (.add (.mul w0 m12) (.mul x1 m02)) (.mul w2 m01)
def mE (d d' m : ℕ) : ℕ := .mul (.mul d d') m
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

def nA (n : ℕ) : ℕ := Nat.add (Nat.mod (Nat.shiftRight n 14) 2048) n1024
def nB (n : ℕ) : ℕ := Nat.add (Nat.mod (Nat.shiftRight n 3) 2048) n1024
def nI (n : ℕ) : ℕ := Nat.mod n 8

/-- The heights of the vertex `s / 756` minus the heights of all vertices, plus the offset. -/
def rowT (T : Tab) (a b s Ux Uy : ℕ) : ℕ :=
  .add (.add (.mul a (.add (.mul Uy (.shiftRight T.Z s)) (.shiftRight T.Y s)))
    (.mul b (.add (.shiftRight T.X s) (.mul Ux (.shiftRight T.NZ s))))) (.shiftRight nOff s)

def nmem (n : ℕ) (l : List ℕ) : Bool := List.rec false (fun m _ ih => Nat.beq n m || ih) l

def rowOk (T : Tab) (fs : List ℕ) (Ux Uy n : ℕ) : Bool :=
  Nat.ble (nI n) 6 &&
    (Nat.beq (Nat.land (rowT T (nA n) (nB n) (.mul 756 (nI n)) Ux Uy) nMsk) nMsk || nmem n fs)

def nW (T : Tab) (a b s : ℕ) : ℕ := .add (.mul a (.shiftRight T.V0 s)) (.mul b (.shiftRight T.V1 s))
def nD (T : Tab) (Px Py s : ℕ) : ℕ :=
  .add (.add (.mul Px (.shiftRight T.V0 s)) (.mul Py (.shiftRight T.V1 s))) (.shiftRight T.V2 s)

/-- The test of a leaf with the rows `r0`, …, `r5`. The corners are packed in `Ux`, `Uy` for the heights, and in `Px`, `Py` for the minors. -/
def leaf2 (T : Tab) (fs : List ℕ) (Ux Uy Px Py r0 r1 r2 r3 r4 r5 : ℕ) : Bool :=
  rowOk T fs Ux Uy r0 && rowOk T fs Ux Uy r1 && rowOk T fs Ux Uy r2 && rowOk T fs Ux Uy r3 && rowOk T fs Ux Uy r4 && rowOk T fs Ux Uy r5 &&
    det6 (nA r0) (.mul nm1 (nB r0)) (nW T (nA r0) (nB r0) (.mul 840 (nI r0))) (nD T Px Py (.mul 840 (nI r0)))
      (nA r1) (nB r1) (.mul nm1 (nB r1)) (nW T (nA r1) (nB r1) (.mul 840 (nI r1))) (.mul nm1 (nW T (nA r1) (nB r1) (.mul 840 (nI r1)))) (nD T Px Py (.mul 840 (nI r1)))
      (nA r2) (nB r2) (.mul nm1 (nB r2)) (nW T (nA r2) (nB r2) (.mul 840 (nI r2))) (.mul nm1 (nW T (nA r2) (nB r2) (.mul 840 (nI r2)))) (nD T Px Py (.mul 840 (nI r2)))
      (nA r3) (nB r3) (.mul nm1 (nB r3)) (nW T (nA r3) (nB r3) (.mul 840 (nI r3))) (.mul nm1 (nW T (nA r3) (nB r3) (.mul 840 (nI r3)))) (nD T Px Py (.mul 840 (nI r3)))
      (nA r4) (nB r4) (.mul nm1 (nB r4)) (nW T (nA r4) (nB r4) (.mul 840 (nI r4))) (.mul nm1 (nW T (nA r4) (nB r4) (.mul 840 (nI r4)))) (nD T Px Py (.mul 840 (nI r4)))
      (nA r5) (nB r5) (nW T (nA r5) (nB r5) (.mul 840 (nI r5))) (nD T Px Py (.mul 840 (nI r5)))

/-- The coordinates of three corners as digits. -/
def pU (p q r : ℕ) : ℕ := .add (.add (.add p (.shiftLeft q 36)) (.shiftLeft r 72)) nU
def pP (p q r : ℕ) : ℕ := .add (.add (.add p (.shiftLeft q 120)) (.shiftLeft r 360)) nP
/-- Row number `s / 25` of a leaf. -/
def rw6 (n s : ℕ) : ℕ := Nat.mod (.shiftRight n s) 33554432

def leafOk (T : Tab) (n : ℕ) (fs : List ℕ) (px py qx qy rx ry : ℕ) : Bool :=
  leaf2 T fs (pU px qx rx) (pU py qy ry) (pP px qx rx) (pP py qy ry)
    (rw6 n 0) (rw6 n 25) (rw6 n 50) (rw6 n 75) (rw6 n 100) (rw6 n 125)

/-- Vertex `s / 108` is lower at all three corners, for one of the two numbers. -/
def blk (t t' s : ℕ) : Bool :=
  Nat.beq (Nat.land (.shiftRight t s) nTop) nTop || Nat.beq (Nat.land (.shiftRight t' s) nTop) nTop
def blks (t t' : ℕ) : Bool :=
  blk t t' 0 && blk t t' 108 && blk t t' 216 && blk t t' 324 && blk t t' 432 && blk t t' 540 && blk t t' 648
def splitOk (T : Tab) (m n Ux Uy : ℕ) : Bool :=
  Nat.beq (Nat.div m 8) (Nat.div n 8) && Nat.ble (nI m) 6 && Nat.ble (nI n) 6 &&
    blks (rowT T (nA m) (nB m) (.mul 756 (nI m)) Ux Uy) (rowT T (nA m) (nB m) (.mul 756 (nI n)) Ux Uy)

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

theorem modEq_of_eq {n a b : ℤ} (h : a = b) : a ≡ b [ZMOD n] := by rw [h]

theorem abs_mul_le {x y A B : ℤ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem sum_lt_pow {b : ℤ} (hb : 0 < b) {z : ℕ → ℤ} {n : ℕ} (h0 : ∀ m < n, 0 ≤ z m) (h1 : ∀ m < n, z m < b) :
    0 ≤ ∑ m ∈ Finset.range n, z m * b ^ m ∧ ∑ m ∈ Finset.range n, z m * b ^ m < b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i0, i1⟩ := ih (fun m hm => h0 m (by omega)) (fun m hm => h1 m (by omega))
    have hp : 0 < b ^ n := pow_pos hb n
    have a0 := mul_nonneg (h0 n (by omega)) hp.le
    have a1 := mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt (h1 n (by omega))) hp.le
    rw [Finset.sum_range_succ, pow_succ]
    constructor
    · linarith
    · linarith

theorem sum_split (b : ℤ) (z : ℕ → ℤ) (m n : ℕ) (h : m < n) :
    ∃ q, ∑ i ∈ Finset.range n, z i * b ^ i = ∑ i ∈ Finset.range m, z i * b ^ i + b ^ m * (z m + b * q) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨0, by rw [Finset.sum_range_succ]; ring⟩
  | succ n hn ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - (m + 1), by omega⟩
    exact ⟨q + z (m + 1 + k) * b ^ k, by rw [Finset.sum_range_succ, hq]; ring⟩

/-- The highest bit of a digit. -/
theorem digit {s n : ℕ} {K : ℕ} {z : ℕ → ℤ} (h0 : ∀ m < n, 0 ≤ z m) (h1 : ∀ m < n, z m < 2 ^ (s + 1))
    (hK : (K : ℤ) ≡ ∑ m ∈ Finset.range n, z m * (2 ^ (s + 1)) ^ m [ZMOD (2 ^ (s + 1)) ^ n]) {m : ℕ} (hm : m < n)
    (hb : K.testBit ((s + 1) * m + s) = true) : 2 ^ s ≤ z m := by
  by_contra hc
  push Not at hc
  have hp : (0 : ℤ) < 2 ^ (s + 1) := by positivity
  obtain ⟨q, hq⟩ := sum_split (2 ^ (s + 1)) z m n hm
  obtain ⟨l0, l1⟩ := sum_lt_pow hp (n := m) (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega))
  obtain ⟨q', hq'⟩ := hK.symm.dvd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
  have e : (K : ℤ) = ∑ i ∈ Finset.range m, z i * (2 ^ (s + 1)) ^ i +
      (2 ^ (s + 1)) ^ m * (z m + 2 ^ (s + 1) * (q + (2 ^ (s + 1)) ^ k * q')) := by
    rw [hq] at hq'
    linear_combination hq'
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, pow_add, pow_mul, ← Nat.div_div_eq_div_mul] at hb
  have hb' : ((K : ℤ) / (2 ^ (s + 1)) ^ m / 2 ^ s) % 2 = 1 := by exact_mod_cast hb
  rw [e, Int.add_mul_ediv_left _ _ (pow_pos hp m).ne', Int.ediv_eq_zero_of_lt l0 l1, zero_add,
    show z m + 2 ^ (s + 1) * (q + (2 ^ (s + 1)) ^ k * q') = z m + 2 ^ s * (2 * (q + (2 ^ (s + 1)) ^ k * q')) by ring,
    Int.add_mul_ediv_left _ _ (by positivity), Int.ediv_eq_zero_of_lt (h0 m hm) hc, zero_add] at hb'
  omega

theorem testBit_of_land {x M i : ℕ} (h : Nat.beq (Nat.land x M) M = true) (hM : M.testBit i = true) :
    x.testBit i = true := by
  have h' : x &&& M = M := Nat.eq_of_beq_eq_true h
  have := congrArg (fun y => Nat.testBit y i) h'
  simp only [Nat.testBit_and, hM, Bool.and_true] at this
  exact this

/-! #### Minors -/

theorem consts2 : ((nN : ℕ) : ℤ) = (2 ^ (119 + 1)) ^ 7 ∧ nm1 + 1 = nN ∧
    ((nOff2 : ℕ) : ℤ) = (2 ^ 119 - 1) * (1 + (2 ^ (119 + 1)) ^ 1 + (2 ^ (119 + 1)) ^ 2 +
      (2 ^ (119 + 1)) ^ 3 + (2 ^ (119 + 1)) ^ 4 + (2 ^ (119 + 1)) ^ 5 + (2 ^ (119 + 1)) ^ 6) ∧
    ∀ m < 7, m ≠ 5 → nMsk2.testBit ((119 + 1) * m + 119) = true := by decide +kernel

theorem cast_nm1 : ((nm1 : ℕ) : ZMod nN) = -1 := by
  have : ((nm1 + 1 : ℕ) : ZMod nN) = 0 := by rw [consts2.2.1]; exact ZMod.natCast_self nN
  push_cast at this
  linear_combination this

/-- `X = 2 ^ 120`, the base for the minors. -/
abbrev bX : ℤ := 2 ^ (119 + 1)

theorem tst_sound {x : ℕ} {k0 k1 k2 k3 k4 k6 : ℤ}
    (hx : (x : ZMod nN) = ((k0 + k1 * bX + k2 * bX ^ 2 + k3 * bX ^ 3 + k4 * bX ^ 4 + k6 * bX ^ 6 : ℤ) : ZMod nN))
    (h0 : |k0| ≤ 2 ^ 118) (h1 : |k1| ≤ 2 ^ 118) (h2 : |k2| ≤ 2 ^ 118) (h3 : |k3| ≤ 2 ^ 118) (h4 : |k4| ≤ 2 ^ 118)
    (h6 : |k6| ≤ 2 ^ 118) (h : tst x = true) : 0 < k0 ∧ 0 < k1 ∧ 0 < k2 ∧ 0 < k3 ∧ 0 < k4 ∧ 0 < k6 := by
  have hx' := hx
  rw [← Int.cast_natCast (R := ZMod nN) x, ZMod.intCast_eq_intCast_iff] at hx'
  let k : ℕ → ℤ := fun m => match m with
    | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | 4 => k4 | 5 => 0 | _ => k6
  have hk : ∀ m < 7, |k m| ≤ 2 ^ 118 := by
    intro m hm
    interval_cases m
    exacts [h0, h1, h2, h3, h4, by simp [k], h6]
  have key : ∀ m < 7, m ≠ 5 → 0 < k m := by
    intro m hm h5
    have hd := digit (s := 119) (n := 7) (K := x + nOff2) (z := fun m => k m + (2 ^ 119 - 1)) ?_ ?_ ?_ hm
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

theorem FD_polar {R : Type*} [CommRing R] (X a0 b0 w0 d0 e0 f0 a1 b1 w1 d1 e1 f1 a2 b2 w2 d2 e2 f2 a3 b3 w3 d3 e3 f3 a4 b4 w4 d4 e4 f4 : R) :
    FD a0 b0 w0 (d0 + e0 * X + f0 * X ^ 3) a1 b1 w1 (d1 + e1 * X + f1 * X ^ 3) a2 b2 w2 (d2 + e2 * X + f2 * X ^ 3) a3 b3 w3 (d3 + e3 * X + f3 * X ^ 3) a4 b4 w4 (d4 + e4 * X + f4 * X ^ 3) =
      FD a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 + FR a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4 * X + FD a0 b0 w0 e0 a1 b1 w1 e1 a2 b2 w2 e2 a3 b3 w3 e3 a4 b4 w4 e4 * X ^ 2 +
      FR a0 b0 w0 d0 f0 a1 b1 w1 d1 f1 a2 b2 w2 d2 f2 a3 b3 w3 d3 f3 a4 b4 w4 d4 f4 * X ^ 3 + FR a0 b0 w0 e0 f0 a1 b1 w1 e1 f1 a2 b2 w2 e2 f2 a3 b3 w3 e3 f3 a4 b4 w4 e4 f4 * X ^ 4 + FD a0 b0 w0 f0 a1 b1 w1 f1 a2 b2 w2 f2 a3 b3 w3 f3 a4 b4 w4 f4 * X ^ 6 := by
  simp only [FR, FD]
  ring

theorem cast_FD {R : Type*} [CommRing R] (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 : ℤ) :
    ((FD a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 : ℤ) : R) = FD (a0 : R) (b0 : R) (w0 : R) (d0 : R) (a1 : R) (b1 : R) (w1 : R) (d1 : R) (a2 : R) (b2 : R) (w2 : R) (d2 : R) (a3 : R) (b3 : R) (w3 : R) (d3 : R) (a4 : R) (b4 : R) (w4 : R) (d4 : R) := by
  simp only [FD, MR, TR]
  push_cast
  ring

theorem MR_bound {a b a' b' : ℤ} (h1 : |a| ≤ 1024) (h2 : |b| ≤ 1024) (h3 : |a'| ≤ 1024) (h4 : |b'| ≤ 1024) :
    |MR a b a' b'| ≤ 2 ^ 21 := by
  have p := abs_le.mp (abs_mul_le h1 h4)
  have q := abs_le.mp (abs_mul_le h3 h2)
  rw [MR, abs_le]
  constructor <;> linarith [p.1, p.2, q.1, q.2]

theorem TR_bound {a b w a' b' w' a'' b'' w'' : ℤ} (h1 : |a| ≤ 1024) (h2 : |b| ≤ 1024) (h3 : |a'| ≤ 1024)
    (h4 : |b'| ≤ 1024) (h5 : |a''| ≤ 1024) (h6 : |b''| ≤ 1024) (g1 : |w| ≤ 2 ^ 21) (g2 : |w'| ≤ 2 ^ 21) (g3 : |w''| ≤ 2 ^ 21) :
    |TR a b w a' b' w' a'' b'' w''| ≤ 2 ^ 44 := by
  have p := abs_le.mp (abs_mul_le g1 (MR_bound h3 h4 h5 h6))
  have q := abs_le.mp (abs_mul_le g2 (MR_bound h1 h2 h5 h6))
  have r := abs_le.mp (abs_mul_le g3 (MR_bound h1 h2 h3 h4))
  rw [TR, abs_le]
  constructor <;> linarith [p.1, p.2, q.1, q.2, r.1, r.2]

theorem FR_bound {a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4 : ℤ}
    (ha0 : |a0| ≤ 1024) (hb0 : |b0| ≤ 1024) (hw0 : |w0| ≤ 2 ^ 21) (hd0 : |d0| ≤ 2 ^ 23) (he0 : |e0| ≤ 2 ^ 23) (ha1 : |a1| ≤ 1024) (hb1 : |b1| ≤ 1024) (hw1 : |w1| ≤ 2 ^ 21) (hd1 : |d1| ≤ 2 ^ 23) (he1 : |e1| ≤ 2 ^ 23) (ha2 : |a2| ≤ 1024) (hb2 : |b2| ≤ 1024) (hw2 : |w2| ≤ 2 ^ 21) (hd2 : |d2| ≤ 2 ^ 23) (he2 : |e2| ≤ 2 ^ 23) (ha3 : |a3| ≤ 1024) (hb3 : |b3| ≤ 1024) (hw3 : |w3| ≤ 2 ^ 21) (hd3 : |d3| ≤ 2 ^ 23) (he3 : |e3| ≤ 2 ^ 23) (ha4 : |a4| ≤ 1024) (hb4 : |b4| ≤ 1024) (hw4 : |w4| ≤ 2 ^ 21) (hd4 : |d4| ≤ 2 ^ 23) (he4 : |e4| ≤ 2 ^ 23) :
    |FR a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4| ≤ 2 ^ 117 := by
  have dd : ∀ {d e d' e' : ℤ}, |d| ≤ 2 ^ 23 → |e| ≤ 2 ^ 23 → |d'| ≤ 2 ^ 23 → |e'| ≤ 2 ^ 23 → |d * e' + d' * e| ≤ 2 ^ 47 := by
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
    (ha0 : |a0| ≤ 1024) (hb0 : |b0| ≤ 1024) (hw0 : |w0| ≤ 2 ^ 21) (hd0 : |d0| ≤ 2 ^ 23) (hf0 : |f0| ≤ 2 ^ 23) (hg0 : |g0| ≤ 2 ^ 23) (hD0 : D0 = ((d0 + f0 * bX + g0 * bX ^ 3 : ℤ) : ZMod nN)) (ha1 : |a1| ≤ 1024) (hb1 : |b1| ≤ 1024) (hw1 : |w1| ≤ 2 ^ 21) (hd1 : |d1| ≤ 2 ^ 23) (hf1 : |f1| ≤ 2 ^ 23) (hg1 : |g1| ≤ 2 ^ 23) (hD1 : D1 = ((d1 + f1 * bX + g1 * bX ^ 3 : ℤ) : ZMod nN)) (ha2 : |a2| ≤ 1024) (hb2 : |b2| ≤ 1024) (hw2 : |w2| ≤ 2 ^ 21) (hd2 : |d2| ≤ 2 ^ 23) (hf2 : |f2| ≤ 2 ^ 23) (hg2 : |g2| ≤ 2 ^ 23) (hD2 : D2 = ((d2 + f2 * bX + g2 * bX ^ 3 : ℤ) : ZMod nN)) (ha3 : |a3| ≤ 1024) (hb3 : |b3| ≤ 1024) (hw3 : |w3| ≤ 2 ^ 21) (hd3 : |d3| ≤ 2 ^ 23) (hf3 : |f3| ≤ 2 ^ 23) (hg3 : |g3| ≤ 2 ^ 23) (hD3 : D3 = ((d3 + f3 * bX + g3 * bX ^ 3 : ℤ) : ZMod nN)) (ha4 : |a4| ≤ 1024) (hb4 : |b4| ≤ 1024) (hw4 : |w4| ≤ 2 ^ 21) (hd4 : |d4| ≤ 2 ^ 23) (hf4 : |f4| ≤ 2 ^ 23) (hg4 : |g4| ≤ 2 ^ 23) (hD4 : D4 = ((d4 + f4 * bX + g4 * bX ^ 3 : ℤ) : ZMod nN))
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
  have hb : ∀ {k : ℤ}, |k| ≤ 2 ^ 117 → |e * k| ≤ 2 ^ 118 := by
    intro k hk
    rw [abs_mul, show |e| = 1 by rcases he with rfl | rfl <;> rfl]
    linarith
  have hb2 : ∀ {k : ℤ}, |2 * k| ≤ 2 ^ 117 → |e * k| ≤ 2 ^ 118 := by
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
  simp only [lam, mE, mT, mM, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, cast_nm1, FD, MR, TR]
  push_cast
  ring

theorem cast_lamN (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 : ℕ) :
    ((lamN (mE d0 d1 (mM a0 b1 a1 (nm1 * b0))) (mE d0 d2 (mM a0 b2 a2 (nm1 * b0))) (mE d0 d3 (mM a0 b3 a3 (nm1 * b0))) (mE d0 d4 (mM a0 b4 a4 (nm1 * b0))) (mE d1 d2 (mM a1 b2 a2 (nm1 * b1))) (mE d1 d3 (mM a1 b3 a3 (nm1 * b1))) (mE d1 d4 (mM a1 b4 a4 (nm1 * b1))) (mE d2 d3 (mM a2 b3 a3 (nm1 * b2))) (mE d2 d4 (mM a2 b4 a4 (nm1 * b2))) (mE d3 d4 (mM a3 b4 a4 (nm1 * b3))) (mT w2 (mM a3 b4 a4 (nm1 * b3)) (nm1 * w3) (mM a2 b4 a4 (nm1 * b2)) w4 (mM a2 b3 a3 (nm1 * b2))) (mT w1 (mM a3 b4 a4 (nm1 * b3)) (nm1 * w3) (mM a1 b4 a4 (nm1 * b1)) w4 (mM a1 b3 a3 (nm1 * b1))) (mT w1 (mM a2 b4 a4 (nm1 * b2)) (nm1 * w2) (mM a1 b4 a4 (nm1 * b1)) w4 (mM a1 b2 a2 (nm1 * b1))) (mT w1 (mM a2 b3 a3 (nm1 * b2)) (nm1 * w2) (mM a1 b3 a3 (nm1 * b1)) w3 (mM a1 b2 a2 (nm1 * b1))) (mT w0 (mM a3 b4 a4 (nm1 * b3)) (nm1 * w3) (mM a0 b4 a4 (nm1 * b0)) w4 (mM a0 b3 a3 (nm1 * b0))) (mT w0 (mM a2 b4 a4 (nm1 * b2)) (nm1 * w2) (mM a0 b4 a4 (nm1 * b0)) w4 (mM a0 b2 a2 (nm1 * b0))) (mT w0 (mM a2 b3 a3 (nm1 * b2)) (nm1 * w2) (mM a0 b3 a3 (nm1 * b0)) w3 (mM a0 b2 a2 (nm1 * b0))) (mT w0 (mM a1 b4 a4 (nm1 * b1)) (nm1 * w1) (mM a0 b4 a4 (nm1 * b0)) w4 (mM a0 b1 a1 (nm1 * b0))) (mT w0 (mM a1 b3 a3 (nm1 * b1)) (nm1 * w1) (mM a0 b3 a3 (nm1 * b0)) w3 (mM a0 b1 a1 (nm1 * b0))) (mT w0 (mM a1 b2 a2 (nm1 * b1)) (nm1 * w1) (mM a0 b2 a2 (nm1 * b0)) w2 (mM a0 b1 a1 (nm1 * b0))) : ℕ) : ZMod nN) =
      ((-1 : ℤ) : ZMod nN) * FD (a0 : ZMod nN) b0 w0 d0 (a1 : ZMod nN) b1 w1 d1 (a2 : ZMod nN) b2 w2 d2 (a3 : ZMod nN) b3 w3 d3 (a4 : ZMod nN) b4 w4 d4 := by
  simp only [lamN, mE, mT, mM, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, cast_nm1, FD, MR, TR]
  push_cast
  ring

theorem det6_sound {a0 b0 w0 d0 e0 f0 a1 b1 w1 d1 e1 f1 a2 b2 w2 d2 e2 f2 a3 b3 w3 d3 e3 f3 a4 b4 w4 d4 e4 f4 a5 b5 w5 d5 e5 f5 : ℤ} {A0 B0 W0 D0 A1 B1 W1 D1 A2 B2 W2 D2 A3 B3 W3 D3 A4 B4 W4 D4 A5 B5 W5 D5 : ℕ}
    (ha0 : |a0| ≤ 1024) (hb0 : |b0| ≤ 1024) (hw0 : |w0| ≤ 2 ^ 21) (hd0 : |d0| ≤ 2 ^ 23) (he0 : |e0| ≤ 2 ^ 23) (hf0 : |f0| ≤ 2 ^ 23)
    (ha1 : |a1| ≤ 1024) (hb1 : |b1| ≤ 1024) (hw1 : |w1| ≤ 2 ^ 21) (hd1 : |d1| ≤ 2 ^ 23) (he1 : |e1| ≤ 2 ^ 23) (hf1 : |f1| ≤ 2 ^ 23)
    (ha2 : |a2| ≤ 1024) (hb2 : |b2| ≤ 1024) (hw2 : |w2| ≤ 2 ^ 21) (hd2 : |d2| ≤ 2 ^ 23) (he2 : |e2| ≤ 2 ^ 23) (hf2 : |f2| ≤ 2 ^ 23)
    (ha3 : |a3| ≤ 1024) (hb3 : |b3| ≤ 1024) (hw3 : |w3| ≤ 2 ^ 21) (hd3 : |d3| ≤ 2 ^ 23) (he3 : |e3| ≤ 2 ^ 23) (hf3 : |f3| ≤ 2 ^ 23)
    (ha4 : |a4| ≤ 1024) (hb4 : |b4| ≤ 1024) (hw4 : |w4| ≤ 2 ^ 21) (hd4 : |d4| ≤ 2 ^ 23) (he4 : |e4| ≤ 2 ^ 23) (hf4 : |f4| ≤ 2 ^ 23)
    (ha5 : |a5| ≤ 1024) (hb5 : |b5| ≤ 1024) (hw5 : |w5| ≤ 2 ^ 21) (hd5 : |d5| ≤ 2 ^ 23) (he5 : |e5| ≤ 2 ^ 23) (hf5 : |f5| ≤ 2 ^ 23)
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

/-- `B = 2 ^ 36`, the base for the heights. -/
abbrev bB : ℤ := 2 ^ (35 + 1)
/-- The modulus `2 ^ 756`. -/
def nM : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- The modulus for the heights. -/
def zM : ℤ := (nM : ℤ)

/-- `B ^ (3 j)`, as a natural number for the kernel. -/
def pB (j : ℕ) : ℤ := ((2 ^ (108 * j) : ℕ) : ℤ)
theorem pB_eq (j : ℕ) : pB j = bB ^ (3 * j) := by
  rw [pB, bB, ← pow_mul]
  push_cast
  congr 1
  omega

/-- The packed data belong to the points `P`. -/
def Tab.Ok (P : List V3) (T : Tab) : Prop :=
  P.length = 7 ∧
  (∀ i < 7, |(P.getD i (0, 0, 0)).1| ≤ 1024 ∧ |(P.getD i (0, 0, 0)).2.1| ≤ 1024 ∧ |(P.getD i (0, 0, 0)).2.2| ≤ 1024) ∧
  (∀ i < 7,
    ((T.Z >>> (756 * i) : ℕ) : ℤ) ≡ ∑ j ∈ Finset.range 7, ((P.getD i (0, 0, 0)).2.2 - (P.getD j (0, 0, 0)).2.2) * pB j [ZMOD zM] ∧
    ((T.NZ >>> (756 * i) : ℕ) : ℤ) ≡ -∑ j ∈ Finset.range 7, ((P.getD i (0, 0, 0)).2.2 - (P.getD j (0, 0, 0)).2.2) * pB j [ZMOD zM] ∧
    ((T.Y >>> (756 * i) : ℕ) : ℤ) ≡ -2048 * (1 + bB + bB ^ 2) * ∑ j ∈ Finset.range 7, ((P.getD i (0, 0, 0)).2.1 - (P.getD j (0, 0, 0)).2.1) * pB j [ZMOD zM] ∧
    ((T.X >>> (756 * i) : ℕ) : ℤ) ≡ 2048 * (1 + bB + bB ^ 2) * ∑ j ∈ Finset.range 7, ((P.getD i (0, 0, 0)).1 - (P.getD j (0, 0, 0)).1) * pB j [ZMOD zM]) ∧
  ∀ i < 7,
    ((T.V0 >>> (840 * i) : ℕ) : ℤ) ≡ (P.getD i (0, 0, 0)).1 [ZMOD nN] ∧
    ((T.V1 >>> (840 * i) : ℕ) : ℤ) ≡ (P.getD i (0, 0, 0)).2.1 [ZMOD nN] ∧
    ((T.V2 >>> (840 * i) : ℕ) : ℤ) ≡ 2048 * (1 + bX + bX ^ 3) * (P.getD i (0, 0, 0)).2.2 [ZMOD nN]

/-- All facts about the constants, in one computation. -/
theorem consts : (∀ i < 7, ((nOff >>> (756 * i) : ℕ) : ℤ) ≡
      ∑ m ∈ Finset.range 21, (2 ^ 35 - 1 + if m / 3 = i then 1 else 0) * ((2 ^ (36 * m) : ℕ) : ℤ) [ZMOD zM]) ∧
    (∀ m < 21, nMsk.testBit ((35 + 1) * m + 35) = true) ∧ (∀ c < 3, nTop.testBit (36 * c + 35) = true) ∧
    ((nU : ℕ) : ℤ) ≡ -2048 * (1 + bB + bB ^ 2) [ZMOD zM] ∧ ((nP : ℕ) : ℤ) ≡ -2048 * (1 + bX + bX ^ 3) [ZMOD nN] ∧
    ((n1024 : ℕ) : ℤ) ≡ -1024 [ZMOD nN] ∧ zM ∣ (nN : ℤ) ∧ zM = bB ^ 21 := by decide +kernel

theorem nOff_eq (i : ℕ) (hi : i < 7) : ((nOff >>> (756 * i) : ℕ) : ℤ) ≡
    ∑ m ∈ Finset.range 21, (2 ^ 35 - 1 + if m / 3 = i then 1 else 0) * bB ^ m [ZMOD zM] := by
  have e : ∀ m : ℕ, bB ^ m = ((2 ^ (36 * m) : ℕ) : ℤ) := by
    intro m
    rw [bB, ← pow_mul]
    push_cast
    rfl
  simp only [e]
  exact consts.1 i hi
theorem nMsk_bit : ∀ m < 21, nMsk.testBit ((35 + 1) * m + 35) = true := consts.2.1
theorem nTop_bit : ∀ c < 3, nTop.testBit (36 * c + 35) = true := consts.2.2.1
theorem nU_eq : ((nU : ℕ) : ℤ) ≡ -2048 * (1 + bB + bB ^ 2) [ZMOD zM] := consts.2.2.2.1
theorem nP_eq : ((nP : ℕ) : ℤ) ≡ -2048 * (1 + bX + bX ^ 3) [ZMOD nN] := consts.2.2.2.2.1
theorem n1024_eq : ((n1024 : ℕ) : ℤ) ≡ -1024 [ZMOD nN] := consts.2.2.2.2.2.1
theorem zM_dvd : zM ∣ (nN : ℤ) := consts.2.2.2.2.2.2.1
theorem zM_eq : zM = bB ^ 21 := consts.2.2.2.2.2.2.2

theorem nA_eq (n : ℕ) : ((nA n : ℕ) : ℤ) ≡ ra n [ZMOD nN] := by
  have h : nA n = n >>> 14 % 2048 + n1024 := rfl
  rw [h, Nat.cast_add, ra, sub_eq_add_neg]
  exact n1024_eq.add_left _
theorem nB_eq (n : ℕ) : ((nB n : ℕ) : ℤ) ≡ rb n [ZMOD nN] := by
  have h : nB n = n >>> 3 % 2048 + n1024 := rfl
  rw [h, Nat.cast_add, rb, sub_eq_add_neg]
  exact n1024_eq.add_left _
theorem ra_bound (n : ℕ) : |ra n| ≤ 1024 := by
  rw [ra, abs_le]
  omega
theorem rb_bound (n : ℕ) : |rb n| ≤ 1024 := by
  rw [rb, abs_le]
  omega

theorem pU_eq (p q r : ℕ) : ((pU p q r : ℕ) : ℤ) ≡
    ((p : ℤ) - 2048) + ((q : ℤ) - 2048) * bB + ((r : ℤ) - 2048) * bB ^ 2 [ZMOD zM] := by
  have h : pU p q r = p + q <<< 36 + r <<< 72 + nU := rfl
  rw [h, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  push_cast
  refine (nU_eq.add_left _).trans (modEq_of_eq ?_)
  ring
set_option exponentiation.threshold 400 in
theorem pP_eq (p q r : ℕ) : ((pP p q r : ℕ) : ℤ) ≡
    ((p : ℤ) - 2048) + ((q : ℤ) - 2048) * bX + ((r : ℤ) - 2048) * bX ^ 3 [ZMOD nN] := by
  have h : pP p q r = p + q <<< 120 + r <<< 360 + nP := rfl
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
    (hv : |v.1| ≤ 1024 ∧ |v.2.1| ≤ 1024 ∧ |v.2.2| ≤ 1024) (hw : |w.1| ≤ 1024 ∧ |w.2.1| ≤ 1024 ∧ |w.2.2| ≤ 1024) :
    |hgt a b (x, y, 2048) v - hgt a b (x, y, 2048) w| ≤ 2 ^ 34 := by
  have sb : ∀ {s t : ℤ}, |s| ≤ 1024 → |t| ≤ 1024 → |s - t| ≤ 2048 := by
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
    a * ((py + qy * B + ry * B ^ 2) * (∑ j ∈ Finset.range 7, ((P.getD i (0, 0, 0)).2.2 - (P.getD j (0, 0, 0)).2.2) * B ^ (3 * j)) +
        -2048 * (1 + B + B ^ 2) * ∑ j ∈ Finset.range 7, ((P.getD i (0, 0, 0)).2.1 - (P.getD j (0, 0, 0)).2.1) * B ^ (3 * j)) +
      b * (2048 * (1 + B + B ^ 2) * (∑ j ∈ Finset.range 7, ((P.getD i (0, 0, 0)).1 - (P.getD j (0, 0, 0)).1) * B ^ (3 * j)) +
        (px + qx * B + rx * B ^ 2) * -∑ j ∈ Finset.range 7, ((P.getD i (0, 0, 0)).2.2 - (P.getD j (0, 0, 0)).2.2) * B ^ (3 * j)) +
      ∑ m ∈ Finset.range 21, g m * B ^ m =
    ∑ m ∈ Finset.range 21, (hd P a b (px, py, 2048) (qx, qy, 2048) (rx, ry, 2048) i (m / 3) (m % 3) + g m) * B ^ m := by
  simp only [add_mul _ _ (B ^ _), Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceDiv, Nat.reduceMod, hd, hgt]
  ring

/-- If the highest bit of a digit is set, then the vertex `j` is lower at the corner `c`. -/
theorem row_bit {P : List V3} {T : Tab} (hT : T.Ok P) {n i px py qx qy rx ry : ℕ} (hi : i < 7)
    (h1 : px ≤ 4096) (h2 : py ≤ 4096) (h3 : qx ≤ 4096) (h4 : qy ≤ 4096) (h5 : rx ≤ 4096) (h6 : ry ≤ 4096)
    {j c : ℕ} (hj : j < 7) (hc : c < 3) (hji : j ≠ i)
    (h : (rowT T (nA n) (nB n) (.mul 756 i) (pU px qx rx) (pU py qy ry)).testBit ((35 + 1) * (3 * j + c) + 35) = true) :
    0 < hd P (ra n) (rb n) (cor px py) (cor qx qy) (cor rx ry) i j c := by
  obtain ⟨-, hP, hT, -⟩ := hT
  obtain ⟨tZ, tN, tY, tX⟩ := hT i hi
  simp only [pB_eq] at tZ tN tY tX
  have hA := (nA_eq n).of_dvd zM_dvd
  have hB := (nB_eq n).of_dvd zM_dvd
  have e : rowT T (nA n) (nB n) (.mul 756 i) (pU px qx rx) (pU py qy ry) =
    nA n * (pU py qy ry * T.Z >>> (756 * i) + T.Y >>> (756 * i)) +
      nB n * (T.X >>> (756 * i) + pU px qx rx * T.NZ >>> (756 * i)) + nOff >>> (756 * i) := rfl
  have key := ((hA.mul (((pU_eq py qy ry).mul tZ).add tY)).add (hB.mul (tX.add ((pU_eq px qx rx).mul tN)))).add (nOff_eq i hi)
  rw [row_poly] at key
  have bd : ∀ m < 21, |hd P (ra n) (rb n) (cor px py) (cor qx qy) (cor rx ry) i (m / 3) (m % 3)| ≤ 2 ^ 34 := by
    intro m hm
    have hm' : m / 3 < 7 := by omega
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
  have hd := digit (s := 35) (n := 21) (z := fun m => hd P (ra n) (rb n) (cor px py) (cor qx qy) (cor rx ry) i (m / 3) (m % 3) +
    (2 ^ 35 - 1 + if m / 3 = i then 1 else 0)) ?_ ?_ (by rw [e, ← zM_eq]; push_cast; exact key) (show 3 * j + c < 21 by omega) h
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

theorem mem_of_nmem {n : ℕ} {l : List ℕ} (h : nmem n l = true) : n ∈ l := by
  induction l with
  | nil => exact absurd h (by simp [nmem])
  | cons m l ih =>
    have h' : (Nat.beq n m || nmem n l) = true := h
    rcases Bool.or_eq_true _ _ |>.mp h' with h | h
    · rw [Nat.eq_of_beq_eq_true h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem rowOk_sound {P : List V3} {T : Tab} (hT : T.Ok P) {fs : List ℕ} {n px py qx qy rx ry : ℕ}
    (h1 : px ≤ 4096) (h2 : py ≤ 4096) (h3 : qx ≤ 4096) (h4 : qy ≤ 4096) (h5 : rx ≤ 4096) (h6 : ry ≤ 4096)
    (h : rowOk T fs (pU px qx rx) (pU py qy ry) n = true) :
    n % 8 < 7 ∧ OkRow P fs (cor px py) (cor qx qy) (cor rx ry) n := by
  simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h7, h⟩ := h
  have hi : n % 8 < 7 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h7)
  refine ⟨hi, ?_⟩
  rcases h with h | h
  · have hl := hT.1
    refine Or.inr ⟨⟨hl ▸ hi, hl ▸ hi⟩, fun k hk => ?_⟩
    rw [hl] at hk
    by_cases hki : k = n % 8
    · exact Or.inl (Or.inl (Or.inl hki))
    · exact Or.inr (below_of_bits fun c hc => row_bit hT hi h1 h2 h3 h4 h5 h6 hk hc hki
        (testBit_of_land h (nMsk_bit _ (by omega))))
  · exact Or.inl (mem_of_nmem h)

theorem splitOk_sound {P : List V3} {T : Tab} (hT : T.Ok P) {m n px py qx qy rx ry : ℕ}
    (h1 : px ≤ 4096) (h2 : py ≤ 4096) (h3 : qx ≤ 4096) (h4 : qy ≤ 4096) (h5 : rx ≤ 4096) (h6 : ry ≤ 4096)
    (h : splitOk T m n (pU px qx rx) (pU py qy ry) = true) :
    ra m = ra n ∧ rb m = rb n ∧ Extr P (cor px py) (cor qx qy) (cor rx ry) (ra m) (rb m) (m % 8) (n % 8) := by
  simp only [splitOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h7⟩, h8⟩, h⟩ := h
  have e : m / 8 = n / 8 := Nat.eq_of_beq_eq_true h0
  have hi : m % 8 < 7 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h7)
  have hj : n % 8 < 7 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h8)
  have hl := hT.1
  refine ⟨?_, ?_, ⟨hl ▸ hi, hl ▸ hj⟩, fun k hk => ?_⟩
  · simp only [ra, Nat.shiftRight_eq_div_pow]
    omega
  · simp only [rb, Nat.shiftRight_eq_div_pow]
    omega
  rw [hl] at hk
  have hb : blk (rowT T (nA m) (nB m) (.mul 756 (nI m)) (pU px qx rx) (pU py qy ry))
      (rowT T (nA m) (nB m) (.mul 756 (nI n)) (pU px qx rx) (pU py qy ry)) (108 * k) = true := by
    simp only [blks, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := h
    interval_cases k
    exacts [b0, b1, b2, b3, b4, b5, b6]
  have bit : ∀ {t c : ℕ}, c < 3 → Nat.beq (Nat.land (Nat.shiftRight t (108 * k)) nTop) nTop = true →
      t.testBit ((35 + 1) * (3 * k + c) + 35) = true := by
    intro t c hc ht
    have := testBit_of_land ht (nTop_bit c hc)
    rw [show Nat.shiftRight t (108 * k) = t >>> (108 * k) from rfl, Nat.testBit_shiftRight] at this
    rw [show (35 + 1) * (3 * k + c) + 35 = 108 * k + (36 * c + 35) by ring]
    exact this
  by_cases hki : k = m % 8
  · exact Or.inl (Or.inl (Or.inl hki))
  by_cases hkj : k = n % 8
  · exact Or.inl (Or.inl (Or.inr hkj))
  simp only [blk, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact Or.inl (Or.inr (below_of_bits fun c hc => row_bit hT hi h1 h2 h3 h4 h5 h6 hk hc hki (bit hc hb)))
  · exact Or.inr (below_of_bits fun c hc => row_bit hT hj h1 h2 h3 h4 h5 h6 hk hc hkj (bit hc hb))

theorem wt_bound {n : ℕ} {v : V3} (hv : |v.1| ≤ 1024 ∧ |v.2.1| ≤ 1024 ∧ |v.2.2| ≤ 1024) : |wt n v| ≤ 2 ^ 21 := by
  have p := abs_le.mp (abs_mul_le (ra_bound n) hv.1)
  have q := abs_le.mp (abs_mul_le (rb_bound n) hv.2.1)
  rw [wt, abs_le]
  constructor <;> linarith [p.1, p.2, q.1, q.2]

theorem dt_bound {x y : ℕ} {v : V3} (hx : x ≤ 4096) (hy : y ≤ 4096)
    (hv : |v.1| ≤ 1024 ∧ |v.2.1| ≤ 1024 ∧ |v.2.2| ≤ 1024) : |dt (cor x y) v| ≤ 2 ^ 23 := by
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

theorem nW_eq {P : List V3} {T : Tab} (hT : T.Ok P) {n : ℕ} (hi : n % 8 < 7) :
    ((nW T (nA n) (nB n) (.mul 840 (nI n)) : ℕ) : ℤ) ≡ wt n (rv P n) [ZMOD nN] := by
  obtain ⟨t0, t1, -⟩ := hT.2.2.2 _ hi
  have e : nW T (nA n) (nB n) (.mul 840 (nI n)) = nA n * T.V0 >>> (840 * (n % 8)) + nB n * T.V1 >>> (840 * (n % 8)) := rfl
  rw [e]
  push_cast
  exact ((nA_eq n).mul t0).add ((nB_eq n).mul t1)

theorem nD_eq {P : List V3} {T : Tab} (hT : T.Ok P) {n px py qx qy rx ry : ℕ} (hi : n % 8 < 7) :
    ((nD T (pP px qx rx) (pP py qy ry) (.mul 840 (nI n)) : ℕ) : ℤ) ≡
      dt (cor px py) (rv P n) + dt (cor qx qy) (rv P n) * bX + dt (cor rx ry) (rv P n) * bX ^ 3 [ZMOD nN] := by
  obtain ⟨t0, t1, t2⟩ := hT.2.2.2 _ hi
  have e : nD T (pP px qx rx) (pP py qy ry) (.mul 840 (nI n)) = pP px qx rx * T.V0 >>> (840 * (n % 8)) +
    pP py qy ry * T.V1 >>> (840 * (n % 8)) + T.V2 >>> (840 * (n % 8)) := rfl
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
  generalize rw6 n 25 = r1 at h
  generalize rw6 n 50 = r2 at h
  generalize rw6 n 75 = r3 at h
  generalize rw6 n 100 = r4 at h
  generalize rw6 n 125 = r5 at h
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

/-! ### The seven points -/

/-- The vertices of `strict7_sept`, times 1000, with the coordinates permuted cyclically. -/
def S0 : List V3 :=
  [(314, 311, -896), (-895, 312, 314), (310, -897, 315), (47, 55, 662), (658, 58, 40), (53, 654, 44), (-487, -492, -477)]

/-- The vertices of `strict7_sept`, times 1000, with the coordinates permuted cyclically. -/
def S1 : List V3 :=
  [(311, -896, 314), (312, 314, -895), (-897, 315, 310), (55, 662, 47), (58, 40, 658), (654, 44, 53), (-492, -477, -487)]

/-- The vertices of `strict7_sept`, times 1000, with the coordinates permuted cyclically. -/
def S2 : List V3 :=
  [(-896, 314, 311), (314, -895, 312), (315, 310, -897), (662, 47, 55), (40, 658, 58), (44, 53, 654), (-477, -487, -492)]


/-- The packed data of `S0`. -/
def T0 : Tab where
  Z := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffdf6ffffffffffffffffffffffffdfaffffffffffffffffffffffffb8cffffffffffffffffffffffffce7ffffffffffffffffffffffffce90000000000000000000000001a3000000000000000000000000209000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffd95ffffffffffffffffffffffffef0ffffffffffffffffffffffffef20000000000000000000000003ac000000000000000000000000204ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffd91ffffffffffffffffffffffffeecffffffffffffffffffffffffeee0000000000000000000000003a800000000000000000000000047300000000000000000000000026a00000000000000000000000026e00000000000000000000000000000000000000000000000000015b00000000000000000000000015c00000000000000000000000061600000000000000000000000031800000000000000000000000010f000000000000000000000000112ffffffffffffffffffffffffea50000000000000000000000000000000000000000000000000000010000000000000000000000004bb00000000000000000000000031700000000000000000000000010e000000000000000000000000111ffffffffffffffffffffffffea3fffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000004baffffffffffffffffffffffffe5cffffffffffffffffffffffffc53ffffffffffffffffffffffffc57ffffffffffffffffffffffff9e9ffffffffffffffffffffffffb44ffffffffffffffffffffffffb46000000000000000000000000000
  NZ := 0x209000000000000000000000000205000000000000000000000000473000000000000000000000000318000000000000000000000000316ffffffffffffffffffffffffe5dffffffffffffffffffffffffdf6fffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000026a00000000000000000000000010f00000000000000000000000010dffffffffffffffffffffffffc54ffffffffffffffffffffffffdfb00000000000000000000000000400000000000000000000000000000000000000000000000000026e000000000000000000000000113000000000000000000000000111ffffffffffffffffffffffffc58ffffffffffffffffffffffffb8cffffffffffffffffffffffffd95ffffffffffffffffffffffffd91fffffffffffffffffffffffffffffffffffffffffffffffffffea4ffffffffffffffffffffffffea3ffffffffffffffffffffffff9eaffffffffffffffffffffffffce7ffffffffffffffffffffffffef0ffffffffffffffffffffffffeed00000000000000000000000015afffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffb45ffffffffffffffffffffffffce8ffffffffffffffffffffffffef1ffffffffffffffffffffffffeee00000000000000000000000015c000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffb460000000000000000000000001a30000000000000000000000003ac0000000000000000000000003a80000000000000000000000006160000000000000000000000004bb0000000000000000000000004ba000000000000000000000000000
  Y := 0x23d00000023d00000023d0000001130000001130000001130000001118000001118000001117ffffff357ffffff357ffffff35800000192000000192000000192000000191800000191800000191800fffdc2ffffffdc2ffffffdc2fffffffffffffffffffffffffffffffffed5ffffffed5ffffffed5ffffffed47fffffed47fffffed47fffffcf87fffffcf87fffffcf87ffffff54fffffff54fffffff54fffffff547ffffff547ffffff54800fffeecffffffeecffffffeed00000012a00000012a000000129fffffffffffffffffffffffffffffffffffe7fffffffe7fffffffe7fffffe227fffffe227fffffe2280000007f00000007f00000007f00000007e80000007e80000007e800fffeee7fffffeee7fffffeee80000012b80000012b80000012b8000000018000000018000000017ffffffffffffffffffffffffffffffffe23ffffffe23ffffffe240000000808000000808000000808000000800000000800000000800000000ca8000000ca8000000ca8000003078000003078000003078000001dd8000001dd8000001dd8000001dc0000001dc0000001dc00000000000000000000000000000000025c80000025c80000025c80000025c00000025c00000025c000fffe6dffffffe6dffffffe6e0000000ab0000000ab0000000aafffffff80fffffff80fffffff80fffffff7f7ffffff7f7ffffff7f7fffffda37fffffda37fffffda37fffffffffffffffffffffffffffffffffff7ffffffff7ffffffff800fffe6e7fffffe6e7fffffe6e8000000ab8000000ab8000000ab7ffffff817ffffff817ffffff817ffffff7ffffffff7ffffffff7fffffffda3ffffffda3ffffffda4000000000800000000800000000800000000000000000000000000000
  X := 0xffffffffffffffffffffffffffffffef1ffffffef1ffffffef1ffffffdc37fffffdc37fffffdc37fffffef4ffffffef4ffffffef4ffffffe717fffffe717fffffe718000000cc0000000cc0000000cbffffffe6f7fffffe6f7fffffe6f80000010e00000010e00000010dfffffffffffffffffffffffffffffffffed17fffffed17fffffed1800000003000000003000000002fffffff7f7ffffff7f7ffffff7f8000001da0000001da0000001d9fffffff7d7ffffff7d7ffffff7d80000023c80000023c80000023c80000012e80000012e80000012e8000000000000000000000000000000001318000001318000001318000000ae0000000ae0000000ae0000003088000003088000003088000000ac0000000ac0000000ac00000010b00000010b00000010affffffffcffffffffcffffffffcffffffece7fffffece7fffffece7fffffffffffffffffffffffffffffffff7c7ffffff7c7ffffff7c8000001d70000001d70000001d6fffffff7a7ffffff7a7ffffff7a80000018e80000018e80000018e8000000808000000808000000807ffffff51fffffff51fffffff5200000008380000008380000008380000000000000000000000000000000025a80000025a80000025a7fffffffdffffffffdffffffffe000ffff33fffffff33fffffff33ffffffe25ffffffe25ffffffe25ffffffcf77fffffcf77fffffcf77fffffe28ffffffe28ffffffe28ffffffda57fffffda57fffffda57ffffffffffffffffffffffffffffffffda37fffffda37fffffda38000001908000001908000001908000000828000000828000000827ffffff53fffffff53fffffff5400000008580000008580000008580000000200000000200000000200000025c80000025c80000025c800000000000000000000000000000
  V0 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000136fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a
  V1 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000137
  V2 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff117fffffffffffffffffffffffffffffffffffffffffffffffffffffffff117fffffffffffffffffffffffffff1180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001600000000000000000000000000000000000000000000000000000000001600000000000000000000000000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000001400000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b00000000000000000000000000000000000000000000000000000000014b00000000000000000000000000014b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d80000000000000000000000000000000000000000000000000000000009d80000000000000000000000000009d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d00000000000000000000000000000000000000000000000000000000009d00000000000000000000000000009d000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3ffffffffffffffffffffffffffffe40000

/-- The packed data of `S1`. -/
def T1 : Tab where
  Z := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffde3ffffffffffffffffffffffffb86ffffffffffffffffffffffffde9ffffffffffffffffffffffffce3000000000000000000000000197ffffffffffffffffffffffffcdf00000000000000000000000021bfffffffffffffffffffffffffffffffffffffffffffffffffffda3000000000000000000000000005ffffffffffffffffffffffffeff0000000000000000000000003b3ffffffffffffffffffffffffefb00000000000000000000000047900000000000000000000000025d00000000000000000000000000000000000000000000000000026300000000000000000000000015c000000000000000000000000611000000000000000000000000158000000000000000000000000215ffffffffffffffffffffffffff9ffffffffffffffffffffffffd9cfffffffffffffffffffffffffffffffffffffffffffffffffffef90000000000000000000000003adffffffffffffffffffffffffef500000000000000000000000031d000000000000000000000000100ffffffffffffffffffffffffea40000000000000000000000001070000000000000000000000000000000000000000000000000004b4ffffffffffffffffffffffffffcffffffffffffffffffffffffe67ffffffffffffffffffffffffc4bffffffffffffffffffffffff9eeffffffffffffffffffffffffc51ffffffffffffffffffffffffb4afffffffffffffffffffffffffffffffffffffffffffffffffffb47000000000000000000000000321000000000000000000000000104ffffffffffffffffffffffffea800000000000000000000000010b0000000000000000000000000040000000000000000000000004b9000000000000000000000000000
  NZ := 0x21c00000000000000000000000047900000000000000000000000021600000000000000000000000031cffffffffffffffffffffffffe68000000000000000000000000321ffffffffffffffffffffffffde400000000000000000000000000000000000000000000000000025cffffffffffffffffffffffffffa000000000000000000000000100ffffffffffffffffffffffffc4c000000000000000000000000105ffffffffffffffffffffffffb86ffffffffffffffffffffffffda2fffffffffffffffffffffffffffffffffffffffffffffffffffd9cffffffffffffffffffffffffea3ffffffffffffffffffffffff9eeffffffffffffffffffffffffea8ffffffffffffffffffffffffdea000000000000000000000000006000000000000000000000000263000000000000000000000000000000000000000000000000000106ffffffffffffffffffffffffc5200000000000000000000000010bffffffffffffffffffffffffce2ffffffffffffffffffffffffeff00000000000000000000000015bffffffffffffffffffffffffef8fffffffffffffffffffffffffffffffffffffffffffffffffffb4b0000000000000000000000000040000000000000000000000001980000000000000000000000003b40000000000000000000000006110000000000000000000000003ae0000000000000000000000004b50000000000000000000000000000000000000000000000000004b9ffffffffffffffffffffffffcdeffffffffffffffffffffffffefb000000000000000000000000157ffffffffffffffffffffffffef4ffffffffffffffffffffffffffbffffffffffffffffffffffffb47000000000000000000000000000
  Y := 0x10480000010480000010480000010280000010280000010280000023980000023980000023980000018c00000018c00000018c00000018b80000018b80000018b7ffffff2e7ffffff2e7ffffff2e800fffefb7fffffefb7fffffefb7ffffffffffffffffffffffffffffffffffdffffffffdffffffffe000000135000000135000000135000000087800000087800000087800000087000000087000000086ffffffe29ffffffe29ffffffe2a000fffefd7fffffefd7fffffefd800000002000000002000000002000000000000000000000000000000000137000000137000000137000000089800000089800000089800000089000000089000000088ffffffe2bffffffe2bffffffe2c000fffdc67fffffdc67fffffdc67fffffecaffffffecaffffffecaffffffec8ffffffec8ffffffec8ffffffffffffffffffffffffffffffffff527ffffff527ffffff527ffffff51fffffff51fffffff51ffffffcf4ffffffcf4ffffffcf5000fffe73ffffffe73ffffffe73fffffff787ffffff787ffffff787ffffff767ffffff767ffffff768000000ad8000000ad8000000ad7fffffffffffffffffffffffffffffffffff7ffffffff7ffffffff7fffffda27fffffda27fffffda2800fffe747fffffe747fffffe747ffffff78fffffff78fffffff78fffffff76fffffff76fffffff770000000ae0000000ae0000000ae0000000008000000008000000007ffffffffffffffffffffffffffffffffda2ffffffda2ffffffda30000000d18000000d18000000d18000001d60000001d60000001d60000001d40000001d40000001d400000030b00000030b00000030b00000025d80000025d80000025d80000025d00000025d00000025d000000000000000000000000000000
  X := 0xffffffffffffffffffffffffffffffdc2ffffffdc2ffffffdc2ffffffeecffffffeecffffffeecffffffeee7fffffeee7fffffeee8000000ca8000000ca8000000ca7fffffe6dffffffe6dffffffe6dffffffe6e7fffffe6e7fffffe6e80000023d00000023d00000023d00000000000000000000000000000000012a00000012a00000012a00000012b80000012b80000012b8000003078000003078000003078000000ab0000000ab0000000ab0000000ab8000000ab8000000ab800000113000000113000000112ffffffed5ffffffed5ffffffed60000000000000000000000000000000000018000000018000000018000001dd8000001dd8000001dd7ffffff80fffffff80fffffff80fffffff817ffffff817ffffff818000001118000001118000001117fffffed47fffffed47fffffed47fffffffe7fffffffe7fffffffe8000000000000000000000000000000001dc0000001dc0000001dbfffffff7f7ffffff7f7ffffff7f7ffffff7ffffffff7ffffffff80000ffff357ffffff357ffffff357fffffcf87fffffcf87fffffcf87fffffe227fffffe227fffffe227fffffe23ffffffe23ffffffe23fffffffffffffffffffffffffffffffffda37fffffda37fffffda37fffffda3ffffffda3ffffffda4000000192000000192000000191fffffff54fffffff54fffffff5500000007f00000007f00000007f00000008080000008080000008080000025c80000025c80000025c8000000000000000000000000000000000008000000008000000008000001918000001918000001917ffffff547ffffff547ffffff5480000007e80000007e80000007e80000008000000008000000008000000025c00000025c00000025bfffffffff7ffffffff7ffffffff800000000000000000000000000000
  V0 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000137
  V1 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc80
  V2 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0c7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff0c7fffffffffffffffffffffffffff0c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a80000000000000000000000000000000000000000000000000000000001a80000000000000000000000000001a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014900000000000000000000000000000000000000000000000000000000014900000000000000000000000000014900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001780000000000000000000000000000000000000000000000000000000001780000000000000000000000000001780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b00000000000000000000000000000000000000000000000000000000009b00000000000000000000000000009b000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe407ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe407ffffffffffffffffffffffffffe4080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d00000000000000000000000000000000000000000000000000000000009d00000000000000000000000000009d000

/-- The packed data of `S2`. -/
def T2 : Tab where
  Z := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffb85ffffffffffffffffffffffffdd9ffffffffffffffffffffffffddd000000000000000000000000194ffffffffffffffffffffffffcdbffffffffffffffffffffffffcdd00000000000000000000000047a00000000000000000000000000000000000000000000000000025400000000000000000000000025700000000000000000000000060f000000000000000000000000156000000000000000000000000157000000000000000000000000225ffffffffffffffffffffffffdac0000000000000000000000000000000000000000000000000000030000000000000000000000003bafffffffffffffffffffffffff01fffffffffffffffffffffffff03000000000000000000000000222ffffffffffffffffffffffffda8ffffffffffffffffffffffffffd0000000000000000000000000000000000000000000000000003b7ffffffffffffffffffffffffefefffffffffffffffffffffffff00ffffffffffffffffffffffffe6affffffffffffffffffffffff9f0ffffffffffffffffffffffffc44ffffffffffffffffffffffffc47fffffffffffffffffffffffffffffffffffffffffffffffffffb46ffffffffffffffffffffffffb48000000000000000000000000323ffffffffffffffffffffffffeaa0000000000000000000000000fe0000000000000000000000001010000000000000000000000004b9000000000000000000000000000000000000000000000000000001000000000000000000000000322ffffffffffffffffffffffffea90000000000000000000000000fd0000000000000000000000001000000000000000000000000004b7fffffffffffffffffffffffffff000000000000000000000000000
  NZ := 0x47a000000000000000000000000226000000000000000000000000222ffffffffffffffffffffffffe6b000000000000000000000000324000000000000000000000000323ffffffffffffffffffffffffb85fffffffffffffffffffffffffffffffffffffffffffffffffffdabffffffffffffffffffffffffda8ffffffffffffffffffffffff9f0ffffffffffffffffffffffffea9ffffffffffffffffffffffffea9ffffffffffffffffffffffffdda000000000000000000000000253fffffffffffffffffffffffffffffffffffffffffffffffffffffcffffffffffffffffffffffffc450000000000000000000000000fe0000000000000000000000000fdffffffffffffffffffffffffddd000000000000000000000000257000000000000000000000000002fffffffffffffffffffffffffffffffffffffffffffffffffffc4800000000000000000000000010100000000000000000000000010000000000000000000000000019500000000000000000000000060f0000000000000000000000003bb0000000000000000000000003b80000000000000000000000000000000000000000000000000004b90000000000000000000000004b8ffffffffffffffffffffffffcdc000000000000000000000000155fffffffffffffffffffffffff01ffffffffffffffffffffffffefeffffffffffffffffffffffffb46ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcdd000000000000000000000000156fffffffffffffffffffffffff02ffffffffffffffffffffffffeffffffffffffffffffffffffffb48000000000000000000000000001000000000000000000000000000
  Y := 0x10e00000010e00000010e00000023c80000023c80000023c80000010b00000010b00000010b00000018e80000018e80000018e7ffffff33fffffff33fffffff34000000190800000190800000190800fffef1ffffffef1ffffffef200000000000000000000000000000000012e80000012e80000012e7fffffffcffffffffcffffffffd0000000808000000808000000807fffffe25ffffffe25ffffffe26000000082800000082800000082800fffdc37fffffdc37fffffdc37fffffed17fffffed17fffffed17ffffffffffffffffffffffffffffffffece7fffffece7fffffece7ffffff51fffffff51fffffff51ffffffcf77fffffcf77fffffcf77ffffff53fffffff53fffffff54000fffef4ffffffef4ffffffef50000000030000000030000000030000001318000001318000001318000000000000000000000000000000000838000000838000000837fffffe28ffffffe28ffffffe29000000085800000085800000085800fffe717fffffe717fffffe717ffffff7f7ffffff7f7ffffff7f8000000ae0000000ae0000000adfffffff7c7ffffff7c7ffffff7c7ffffffffffffffffffffffffffffffffda57fffffda57fffffda58000000020000000020000000020000000cc0000000cc0000000cc0000001da0000001da0000001da0000003088000003088000003088000001d70000001d70000001d700000025a80000025a80000025a80000000000000000000000000000000025c80000025c80000025c800fffe6f7fffffe6f7fffffe6f7ffffff7d7ffffff7d7ffffff7d8000000ac0000000ac0000000abfffffff7a7ffffff7a7ffffff7a7fffffffdffffffffdffffffffdffffffda37fffffda37fffffda3800000000000000000000000000000
  X := 0xffffffffffffffffffffffffffffffefb7fffffefb7fffffefb7fffffefd7fffffefd7fffffefd7fffffdc67fffffdc67fffffdc67fffffe73ffffffe73ffffffe73ffffffe747fffffe747fffffe748000000d18000000d18000000d1800000104800000104800000104800000000000000000000000000000000002000000002000000001ffffffecaffffffecaffffffecafffffff787ffffff787ffffff787ffffff78fffffff78fffffff790000001d60000001d60000001d60000001028000001028000001027fffffffdffffffffdffffffffdfffffffffffffffffffffffffffffffffec8ffffffec8ffffffec8fffffff767ffffff767ffffff767ffffff76fffffff76fffffff770000001d40000001d40000001d40000002398000002398000002398000001350000001350000001350000001370000001370000001370000000000000000000000000000000000ad8000000ad8000000ad8000000ae0000000ae0000000ae00000030b00000030b00000030b00000018c00000018c00000018c0000000878000000878000000878000000898000000898000000897ffffff527ffffff527ffffff5280000000000000000000000000000000000080000000080000000080000025d80000025d80000025d80000018b80000018b80000018b800000087000000087000000087000000089000000089000000088fffffff51fffffff51fffffff51fffffffff7ffffffff7ffffffff80000000000000000000000000000000025d00000025d00000025d000ffff2e7ffffff2e7ffffff2e7fffffe29ffffffe29ffffffe29ffffffe2bffffffe2bffffffe2bffffffcf4ffffffcf4ffffffcf4ffffffda27fffffda27fffffda27fffffda2ffffffda2ffffffda3000000000000000000000000000000
  V0 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc80
  V1 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000136fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a
  V2 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff09ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff09ffffffffffffffffffffffffffff0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014700000000000000000000000000000000000000000000000000000000014700000000000000000000000000014700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d00000000000000000000000000000000000000000000000000000000001d00000000000000000000000000001d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b80000000000000000000000000000000000000000000000000000000001b80000000000000000000000000001b800ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3f7ffffffffffffffffffffffffffe3f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c00000000000000000000000000000000000000000000000000000000009c00000000000000000000000000009c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b80000000000000000000000000000000000000000000000000000000009b80000000000000000000000000009b800

theorem tab0 : T0.Ok S0 := by unfold Tab.Ok; decide +kernel
theorem tab1 : T1.Ok S1 := by unfold Tab.Ok; decide +kernel
theorem tab2 : T2.Ok S2 := by unfold Tab.Ok; decide +kernel

end MinimalityExtra.ViewCover
