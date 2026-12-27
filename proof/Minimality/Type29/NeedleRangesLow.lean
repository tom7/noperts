module

public import Minimality.Type29.NeedleRanges

/-!
# Type 29: on the main side with `k < 1` the solid is a needle

The same argument as in `NeedleRanges`. With `n = 1 - k`, `d = k - m`, `D = d + l` and `B₀ = 1 - δ + f` the rows give

* `m D (m N + n M) ≤ k (1 - d) B₀ w` (`row_m`), and with it upper bounds for `w / B₀`,
* `d N < M` (`d_lt`),
* the row `row18` between `n` and `w / B₀`, which comes from the row (18),
* the rows `Red.weak_row` and `Red.strong_row`.

Then `l = m z`, `m = k t`, `n = z s`, `M = y N` and `m x = k w u` for numbers `s`, `t`, `z`, `y`, `u` in the unit interval, and certificates
(`search/box-certificate/type29-needle.cc`) show that `z` and `l` are small (`ranges`).
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.Ranges

open BoxCert Compact.Local

/-- The rows for `k < 1`. -/
structure SysLt (h k l m r f δ N M L x w : ℝ) : Prop extends Sys h k l m r f δ N M L x w where
  k1 : k < 1
  xw : x * w < M
  δ_lt : δ < h * (1 + f)
  G : 0 ≤ m * (1 - h) - (1 - k) * (h + l)
  AXAZ : m * (m * N) + m * (1 - k - k) * M ≤ k * (1 - k) * L
  AX : 4 * (l * (k * M - (m - l) * N)) ≤ (k * w - (m - l - l) * x) ^ 2
  W18 : (1 - k) * (1 - δ + f) ^ 2 ≤ (m * (1 - h) - (1 - k) * (h + l)) * ((1 + l) * M + (h + l) * (N - M) - x * (1 - δ + f)) +
    (1 - k) * (1 - δ + f) * ((1 + l) * w + (h + l) * (x - w))

/-! ### The certificates -/

namespace Low

section rows
variable {R : Type} [Add R] [Sub R] [Mul R] [OfNat R 1] [OfNat R 2] [OfNat R 4] [OfNat R 10] [OfNat R 12] [OfNat R 25] [OfNat R 52] [OfNat R 79] [OfNat R 100]
  [OfNat R 286] [OfNat R 1000]

/-- `D / k` -/
def P (t z : R) : R := 1 - t + t * z
/-- `1 + l` -/
def S (k t z : R) : R := 1 + k * t * z
/-- `(m N + n M) / N` -/
def U (k t y : R) : R := k * t + (1 - k) * y
/-- `(d + 2 l)² D / k` -/
def A (k t z : R) : R := (k * (1 - t) + 2 * (k * t * z)) * (k * (1 - t) + 2 * (k * t * z)) * P t z

/-- `row18` with `w S² m ≤ l B₀`. -/
def quad (k s t z : R) : R := s * P t z * (S k t z * S k t z - z * (k * t) * P t z) - (1 - t) * S k t z * (S k t z - k * t * P t z)
/-- `row18` with `w_le`. -/
def row18 (k s t z y : R) : R :=
  s * (S k t z * S k t z * (k * t + (1 - k)) * y - S k t z * (k * t * z) * P t z * U k t y) -
    ((1 - t) * S k t z - (1 - k) * P t z) * (S k t z - k * t * P t z) * (k * t) * U k t y
/-- `far`. -/
def far (k t z y : R) : R := t * (k * t) - (1 - k) * (k * t * z) - y * (t * (2 * k - 1) + (1 - k) * (1 - k * t * z))
/-- The row of `A` with `ζ = x / w`, where `u = m ζ / k`. -/
def motion (k t z y u : R) : R :=
  4 * (y - t + t * z) * S k t z * (k * u + (1 - k)) * (1 + z * (k * u)) - (1 + (2 * z - 1) * u) * (1 + (2 * z - 1) * u) * k * P t z * U k t y
/-- `Red.weak_row`. -/
def weak (k t z y : R) : R := 4 * k * (y - t + t * z) * S k t z * (k * t + (1 - k)) - A k t z * U k t y
/-- `Red.strong_row` at a lower bound `y` of `M / N`. -/
def strong (k t z y r : R) : R :=
  4 * k * (y - t + t * z) * S k t z * S k t z * (k * t + (1 - k)) * (1 - z) - A k t z * U k t y * (k * t * z + r)

/-- The rows for the last ranges. -/
def rows (k s t z y r : R) : List R :=
  [ strong k t z y r, strong k t z r r, row18 k s t z y, far k t z y, k * (1 - t) - y, k * P t z * (1 - z) - k * t * z - r, 25 * z - 12 ]
end rows

/-- The certificate for `z_lt`. -/
def treeZ : Tree :=
  .split 3 (.split 1 (.split 1 (.leaf [250, 2, 316, 531, 0, 0]) (.split 3 (.split 0 (.leaf [1, 0, 0, 10, 1, 0]) (.leaf [2, 8, 0, 15, 0, 0])) (.split 2
    (.split 4 (.leaf [13, 8, 0, 41, 25, 1]) (.leaf [13, 8, 0, 47, 0, 1])) (.split 4 (.leaf [17, 8, 0, 45, 30, 0]) (.leaf [7, 4, 0, 21, 0, 0])))))
    (.split 4 (.split 2 (.leaf [15, 9, 0, 54, 76, 1]) (.leaf [9, 6, 0, 33, 45, 0])) (.split 3 (.split 0 (.leaf [6, 13, 47, 31, 0, 0]) (.leaf [2, 22,
    18, 21, 0, 0])) (.split 1 (.split 3 (.split 4 (.split 0 (.split 2 (.leaf [63, 1, 348, 77, 1, 1]) (.leaf [219, 1, 1199, 260, 1, 1])) (.split 0
    (.split 0 (.split 1 (.split 1 (.split 3 (.leaf [18, 63, 87, 132, 3, 0]) (.split 2 (.split 4 (.split 4 (.split 1 (.leaf [168, 115, 0, 605, 73, 7])
    (.split 3 (.leaf [341, 556, 1846, 1132, 134, 0]) (.split 4 (.leaf [49, 30, 0, 168, 219, 2]) (.leaf [796, 693, 3276, 1114, 164, 18])))) (.leaf [70,
    73, 312, 117, 0, 2])) (.leaf [22, 26, 107, 41, 0, 1])) (.leaf [142, 128, 554, 227, 24, 0]))) (.leaf [9, 20, 96, 0, 5, 0])) (.leaf [0, 7, 9, 0, 0,
    0])) (.leaf [0, 80, 0, 0, 0, 1])) (.leaf [1, 45, 2, 1, 1, 1]))) (.split 2 (.leaf [15, 23, 95, 30, 0, 1]) (.leaf [10, 15, 62, 19, 0, 0]))) (.split 2
    (.leaf [47, 14, 162, 0, 0, 4]) (.leaf [10, 3, 30, 0, 0, 0]))) (.leaf [1, 4, 15, 0, 0, 0]))))) (.split 4 (.split 3 (.leaf [96, 1, 16, 60, 252, 1])
    (.leaf [16, 0, 0, 22, 58, 0])) (.split 1 (.leaf [12, 0, 0, 0, 0, 1]) (.leaf [17, 6, 69, 0, 0, 1])))

/-- The certificate for `NM`. -/
def treeNM : Tree :=
  .split 2 (.split 1 (.split 0 (.leaf [296, 0, 348, 0, 498]) (.split 3 (.leaf [8, 11, 17, 0, 3]) (.leaf [661, 0, 758, 0, 48]))) (.split 0 (.leaf [0, 0,
    0, 0, 3]) (.leaf [0, 732, 0, 0, 279]))) (.leaf [0, 0, 0, 1, 0])

/-- `1 - t < 52/100` -/
def treeT : Tree :=
  .split 1 (.split 2 (.split 1 (.leaf [11, 1, 0, 0, 5, 0, 0, 0]) (.split 0 (.split 2 (.split 1 (.leaf [2, 0, 0, 0, 3, 0, 0, 0]) (.split 3 (.leaf [39,
    1, 0, 0, 87, 0, 0, 1]) (.leaf [95, 3, 0, 0, 128, 0, 0, 2]))) (.split 3 (.leaf [72, 12, 25, 0, 138, 0, 0, 1]) (.leaf [9, 2, 0, 0, 0, 0, 0, 0])))
    (.leaf [1, 0, 20, 0, 7, 0, 0, 0]))) (.leaf [0, 0, 0, 0, 0, 0, 1, 0])) (.leaf [0, 0, 0, 0, 0, 0, 0, 1])

/-- `1 - k < 1/25` -/
def treeN : Tree :=
  .split 2 (.split 0 (.split 1 (.split 4 (.split 3 (.split 2 (.split 0 (.leaf [25, 1, 0, 72, 14, 0, 0, 0, 2]) (.split 0 (.leaf [191, 6, 0, 0, 381, 0,
    0, 0, 7]) (.leaf [0, 0, 336, 67, 46, 0, 0, 0, 1]))) (.leaf [15, 2, 10, 0, 30, 0, 0, 0, 0])) (.leaf [880, 28, 0, 0, 0, 0, 0, 1, 31])) (.leaf [0,
    1032, 0, 0, 0, 0, 0, 1, 36])) (.split 1 (.split 1 (.split 2 (.split 2 (.split 0 (.leaf [0, 0, 0, 0, 0, 0, 0, 0, 2]) (.split 3 (.leaf [228, 12, 336,
    1070, 10, 0, 0, 0, 23]) (.leaf [58, 3, 147, 198, 0, 0, 0, 0, 13]))) (.split 3 (.leaf [48, 3, 23, 195, 3, 0, 0, 0, 0]) (.leaf [17, 1, 5, 58, 0, 0,
    0, 0, 0]))) (.split 4 (.split 3 (.split 2 (.leaf [13, 1, 12, 51, 2, 0, 0, 0, 0]) (.split 2 (.leaf [20, 3, 20, 72, 5, 0, 0, 0, 0]) (.leaf [46, 7,
    43, 148, 14, 0, 1, 0, 0]))) (.leaf [7, 0, 1, 12, 0, 0, 0, 0, 0])) (.leaf [3, 9, 1, 12, 0, 0, 0, 0, 0]))) (.split 2 (.leaf [187, 2, 12, 749, 0, 0,
    0, 0, 7]) (.leaf [51, 10, 28, 215, 0, 0, 0, 0, 0]))) (.leaf [307, 0, 0, 1228, 0, 0, 0, 0, 4]))) (.split 1 (.leaf [1, 0, 20, 0, 7, 0, 0, 0, 0])
    (.leaf [7, 0, 58, 43, 9, 0, 0, 0, 0]))) (.leaf [0, 0, 0, 0, 0, 0, 1, 0, 0])

/-- `l < 1/25` -/
def treeL : Tree :=
  .split 0 (.split 2 (.split 2 (.split 1 (.split 2 (.split 2 (.leaf [0, 0, 0, 0, 0, 0, 0, 0, 0, 2]) (.split 0 (.leaf [129, 6, 0, 156, 179, 0, 0, 0, 0,
    1]) (.split 3 (.leaf [723, 31, 164, 0, 1482, 0, 0, 0, 0, 13]) (.leaf [18, 1, 0, 0, 0, 0, 0, 0, 0, 1])))) (.leaf [560, 35, 67, 56, 1078, 0, 0, 1,
    19, 0])) (.split 1 (.split 2 (.split 1 (.split 2 (.leaf [0, 0, 0, 0, 0, 0, 0, 0, 0, 12]) (.split 2 (.split 0 (.leaf [441, 19, 0, 1766, 0, 0, 0, 0,
    0, 6]) (.split 3 (.leaf [843, 39, 237, 3487, 0, 0, 0, 0, 0, 38]) (.leaf [194, 9, 52, 777, 0, 0, 0, 0, 0, 9]))) (.leaf [331, 16, 15, 1320, 0, 0, 0,
    0, 10, 0]))) (.leaf [60, 1, 0, 242, 0, 0, 0, 0, 0, 3])) (.leaf [172, 11, 0, 687, 0, 0, 0, 0, 8, 0])) (.leaf [14, 0, 0, 57, 0, 0, 0, 0, 0, 1])))
    (.split 1 (.split 2 (.leaf [169, 25, 0, 0, 317, 0, 0, 1, 8, 0]) (.leaf [107, 27, 0, 0, 174, 0, 0, 1, 4, 0])) (.split 1 (.split 3 (.leaf [27, 5, 0,
    107, 0, 0, 0, 0, 1, 0]) (.leaf [114, 18, 0, 330, 0, 0, 0, 0, 3, 0])) (.leaf [7, 0, 0, 28, 0, 0, 0, 0, 0, 0])))) (.leaf [0, 0, 0, 0, 0, 0, 1, 0, 0,
    0])) (.split 1 (.leaf [1, 1, 555, 1, 141, 1, 1, 1, 3, 1]) (.leaf [0, 0, 78, 29, 5, 0, 0, 0, 1, 0]))

/-- `l < 79/1000 r` -/
def treeR : Tree :=
  .split 2 (.split 2 (.split 2 (.split 1 (.split 2 (.leaf [0, 0, 0, 0, 0, 71, 0, 0, 0, 0, 1]) (.split 0 (.split 2 (.split 3 (.leaf [1039, 5, 235, 0,
    2127, 0, 0, 0, 0, 0, 1]) (.leaf [548, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) (.leaf [0, 0, 4, 0, 1, 0, 0, 1, 0, 23, 0])) (.leaf [0, 0, 11, 0, 3, 0, 0, 0,
    0, 0, 0]))) (.split 0 (.split 1 (.split 1 (.split 2 (.leaf [497, 0, 57, 2012, 0, 37, 0, 0, 0, 0, 1]) (.split 2 (.split 3 (.split 2 (.leaf [934, 0,
    230, 3749, 45, 0, 0, 0, 0, 0, 1]) (.leaf [3541, 118, 906, 14342, 113, 0, 0, 0, 0, 0, 1])) (.leaf [931, 0, 203, 3464, 0, 0, 0, 0, 0, 6, 1])) (.leaf
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0]))) (.leaf [709, 0, 0, 2836, 0, 32, 0, 0, 0, 0, 1])) (.leaf [3333, 0, 0, 13349, 0, 45, 0, 0, 0, 0, 1])) (.leaf [0,
    0, 17, 5, 2, 0, 0, 0, 0, 0, 0]))) (.leaf [0, 0, 2, 3, 0, 0, 0, 1, 2, 28, 0])) (.leaf [0, 0, 0, 0, 0, 0, 0, 1, 3, 11, 0])) (.leaf [0, 0, 0, 0, 0, 0,
    0, 1, 3, 5, 0])

/-- The bound for `w`. -/
def treeW : Tree :=
  .split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf [0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 3]) (.leaf [0, 0, 0, 27, 7, 0, 0, 0, 0, 0, 4])) (.split 0
    (.split 2 (.split 1 (.split 3 (.split 3 (.leaf [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]) (.split 4 (.leaf [722, 29, 148, 0, 1510, 0, 0, 0, 0, 0, 7])
    (.leaf [0, 16, 0, 2, 1, 0, 0, 0, 0, 0, 0]))) (.leaf [21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.split 1 (.split 0 (.leaf [400, 17, 0, 1637, 0, 0, 0, 0,
    0, 7, 4]) (.split 0 (.split 1 (.split 4 (.split 2 (.split 2 (.leaf [0, 0, 1, 200, 42, 0, 0, 0, 0, 0, 27]) (.split 3 (.split 4 (.leaf [0, 0, 0, 0,
    0, 3, 0, 0, 0, 1, 0]) (.split 3 (.leaf [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]) (.split 3 (.leaf [0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0]) (.split 3 (.leaf [0,
    0, 0, 6, 4, 0, 0, 0, 0, 0, 0]) (.split 1 (.split 3 (.leaf [0, 0, 0, 17, 9, 0, 0, 0, 0, 0, 0]) (.split 1 (.split 3 (.leaf [0, 0, 58, 389, 206, 0, 0,
    0, 0, 0, 0]) (.split 4 (.leaf [0, 0, 0, 8, 0, 5, 0, 0, 0, 0, 0]) (.leaf [7460, 323, 1802, 28460, 1389, 0, 0, 0, 0, 0, 84]))) (.leaf [0, 0, 0, 34,
    0, 0, 0, 0, 0, 0, 0]))) (.leaf [0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0])))))) (.leaf [71, 0, 13, 234, 0, 0, 0, 0, 0, 0, 1]))) (.leaf [191, 8, 29, 771, 0,
    0, 0, 0, 0, 0, 0])) (.leaf [903, 141, 109, 3722, 0, 0, 0, 0, 0, 0, 8])) (.leaf [0, 0, 0, 9, 0, 0, 0, 0, 0, 3, 1])) (.leaf [0, 0, 543, 149, 35, 0,
    0, 0, 0, 0, 0]))) (.leaf [0, 0, 0, 7, 0, 0, 0, 0, 0, 2, 1]))) (.leaf [0, 0, 0, 0, 0, 0, 0, 1, 0, 43, 0])) (.leaf [0, 0, 1852, 736, 122, 0, 0, 3,
    14, 0, 0]))) (.leaf [0, 0, 2, 3, 0, 0, 0, 1, 2, 28, 0])) (.leaf [0, 0, 0, 0, 0, 0, 0, 1, 3, 11, 0])) (.leaf [0, 0, 0, 0, 0, 0, 0, 1, 3, 5, 0])

/-- The certificate for `A_pos`. -/
def treeA : Tree :=
  .split 1 (.leaf [90, 3, 1, 151]) (.leaf [15, 1, 0, 29])

section
variable {k s t z y r : ℝ} (hk : k = 1 - z * s) (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 < t ∧ t < 1) (hz : 0 < z ∧ z ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
include hk hs ht hz hy hr

omit hk in
/-- `Tree.sound` on the unit box, with `p = P t`. -/
theorem cert {g : List Expr} {T : Tree} (h : T.check g (P (.var 1) (.var 2) * .var 1) unit = true) (hg : ∀ a ∈ g, a.val ⟨s, t, z, y, r⟩ ≤ 0) : False := by
  have h1 := ht.1.le
  have h2 := ht.2.le
  have h3 := hz.1.le
  have hP : 0 < P t z := by unfold P; linarith [mul_pos ht.1 hz.1]
  exact Ranges.cert h ⟨s, t, z, y, r⟩ (fun i => by fin_cases i <;> simp [V5.at, *]) (by simpa [P, Expr.val, V5.at] using mul_pos hP ht.1) hg

/-- `2 l < m` -/
theorem z_lt (htr : t ≤ r) (h : ∀ a ∈ [motion k t z y r, quad k s t z, far k t z y, k * (1 - t) - y], a ≤ 0) : z < 12 / 25 := by
  subst hk
  by_contra! hc
  have h1 : 12 - 25 * z ≤ 0 := by linarith
  refine cert hs ht hz hy hr (T := treeZ) (g := [motion (1 - .var 2 * .var 0) (.var 1) (.var 2) (.var 3) (.var 4),
    quad (1 - .var 2 * .var 0) (.var 0) (.var 1) (.var 2), far (1 - .var 2 * .var 0) (.var 1) (.var 2) (.var 3), (1 - .var 2 * .var 0) * (1 - .var 1) - .var 3,
    .var 1 - .var 4, 12 - 25 * .var 2]) (by decide +kernel) ?_
  simpa [motion, quad, far, U, S, P, Expr.val, V5.at, or_imp, forall_and, h1, htr] using h

/-- `N` isn't close to `M`. -/
theorem NM (h : ∀ a ∈ [weak k t z y, quad k s t z, k * (1 - t) - y, 25 * z - 12], a ≤ 0) :
    0 < 4 * k * (k * t * (S k t z * S k t z) - (k * t + (1 - k)) * (k * t + (1 - k))) -
      (k * (1 - t) + 2 * (k * t * z)) * (k * (1 - t) + 2 * (k * t * z)) * (k * t) * S k t z := by
  subst hk
  by_contra! hc
  refine cert hs ht hz hy hr (T := treeNM) (g := [weak (1 - .var 2 * .var 0) (.var 1) (.var 2) (.var 3),
    quad (1 - .var 2 * .var 0) (.var 0) (.var 1) (.var 2), (1 - .var 2 * .var 0) * (1 - .var 1) - .var 3, 25 * .var 2 - 12,
    4 * (1 - .var 2 * .var 0) * ((1 - .var 2 * .var 0) * .var 1 * (S (1 - .var 2 * .var 0) (.var 1) (.var 2) * S (1 - .var 2 * .var 0) (.var 1) (.var 2)) -
      ((1 - .var 2 * .var 0) * .var 1 + (1 - (1 - .var 2 * .var 0))) * ((1 - .var 2 * .var 0) * .var 1 + (1 - (1 - .var 2 * .var 0)))) -
      ((1 - .var 2 * .var 0) * (1 - .var 1) + 2 * ((1 - .var 2 * .var 0) * .var 1 * .var 2)) *
        ((1 - .var 2 * .var 0) * (1 - .var 1) + 2 * ((1 - .var 2 * .var 0) * .var 1 * .var 2)) * ((1 - .var 2 * .var 0) * .var 1) *
        S (1 - .var 2 * .var 0) (.var 1) (.var 2)]) (by decide +kernel) ?_
  simp [weak, quad, A, U, S, P, Expr.val, V5.at] at h hc ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hc⟩

theorem rows_cert {g : List Expr} {T : Tree} (hT : T.check (rows (1 - .var 2 * .var 0) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) ++ g)
    (P (.var 1) (.var 2) * .var 1) unit = true) (h : ∀ a ∈ rows k s t z y r, a ≤ 0) (hg : ∀ a ∈ g, a.val ⟨s, t, z, y, r⟩ ≤ 0) : False := by
  subst hk
  refine cert hs ht hz hy hr hT fun a ha => (List.mem_append.1 ha).elim (fun h' => ?_) (hg a)
  clear ha; revert a
  simpa [rows, strong, row18, far, A, U, S, P, Expr.val, V5.at, or_imp, forall_and] using h

/-- **The ranges in the unit box.** -/
theorem ranges (h : ∀ a ∈ rows k s t z y r, a ≤ 0) : 1 - t < 52 / 100 ∧ 1 - k < 1 / 25 ∧ k * t * z < 1 / 25 ∧ k * t * z < 79 / 1000 * r ∧
    286 * (k * t * z) * (k * P t z) * U k t y < 10 * k * (S k t z * S k t z) * (k * t + (1 - k)) * y := by
  have h1 : 1 - t < 52 / 100 := by
    by_contra! hc
    refine rows_cert hk hs ht hz hy hr (T := treeT) (g := [52 - 100 * (1 - .var 1)]) (by decide +kernel) h ?_
    simp [Expr.val, V5.at]; linarith
  have h2 : 1 - k < 1 / 25 := by
    by_contra! hc
    refine rows_cert hk hs ht hz hy hr (T := treeN) (g := [100 * (1 - .var 1) - 52, 1 - 25 * (1 - (1 - .var 2 * .var 0))]) (by decide +kernel) h ?_
    simp [Expr.val, V5.at]; constructor <;> linarith
  have h3 : k * t * z < 1 / 25 := by
    by_contra! hc
    refine rows_cert hk hs ht hz hy hr (T := treeL) (g := [100 * (1 - .var 1) - 52, 25 * (1 - (1 - .var 2 * .var 0)) - 1,
      1 - 25 * ((1 - .var 2 * .var 0) * .var 1 * .var 2)]) (by decide +kernel) h ?_
    simp [Expr.val, V5.at, ← hk]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  refine ⟨h1, h2, h3, ?_, ?_⟩ <;> by_contra! hc
  · refine rows_cert hk hs ht hz hy hr (T := treeR) (g := [100 * (1 - .var 1) - 52, 25 * (1 - (1 - .var 2 * .var 0)) - 1,
      25 * ((1 - .var 2 * .var 0) * .var 1 * .var 2) - 1, 79 * .var 4 - 1000 * ((1 - .var 2 * .var 0) * .var 1 * .var 2)]) (by decide +kernel) h ?_
    simp [Expr.val, V5.at, ← hk]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h1, h2, h3, hc]
  · refine rows_cert hk hs ht hz hy hr (T := treeW) (g := [100 * (1 - .var 1) - 52, 25 * (1 - (1 - .var 2 * .var 0)) - 1,
      25 * ((1 - .var 2 * .var 0) * .var 1 * .var 2) - 1,
      10 * (1 - .var 2 * .var 0) * (S (1 - .var 2 * .var 0) (.var 1) (.var 2) * S (1 - .var 2 * .var 0) (.var 1) (.var 2)) *
        ((1 - .var 2 * .var 0) * .var 1 + (1 - (1 - .var 2 * .var 0))) * .var 3 -
      286 * ((1 - .var 2 * .var 0) * .var 1 * .var 2) * ((1 - .var 2 * .var 0) * P (.var 1) (.var 2)) * U (1 - .var 2 * .var 0) (.var 1) (.var 3)])
      (by decide +kernel) h ?_
    simp [S, U, P, Expr.val, V5.at, ← hk] at hc ⊢; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `x (k w - q x) < k M - q N`: with `row18` this follows from `far`. -/
theorem A_pos (h : row18 k s t z y ≤ 0) (hz' : z ≤ 1 / 10) (ht' : 1 - t ≤ 52 / 100) :
    k * t * (k * k * t) * (P t z * P t z) * U k t y < (k * t * (k * t) - s * (k * (1 - t) * y + k * (k * t * z) * (1 - y))) *
      (S k t z * S k t z) * (k * t + (1 - k)) := by
  subst hk
  by_contra! hc
  have h1 : 10 * z - 1 ≤ 0 := by linarith
  have h2 : 100 * (1 - t) - 52 ≤ 0 := by linarith
  refine cert hs ht hz hy hr (T := treeA) (g := [row18 (1 - .var 2 * .var 0) (.var 0) (.var 1) (.var 2) (.var 3), 10 * .var 2 - 1,
    100 * (1 - .var 1) - 52, ((1 - .var 2 * .var 0) * .var 1 * ((1 - .var 2 * .var 0) * .var 1) - .var 0 * ((1 - .var 2 * .var 0) * (1 - .var 1) * .var 3 +
      (1 - .var 2 * .var 0) * ((1 - .var 2 * .var 0) * .var 1 * .var 2) * (1 - .var 3))) *
      (S (1 - .var 2 * .var 0) (.var 1) (.var 2) * S (1 - .var 2 * .var 0) (.var 1) (.var 2)) * ((1 - .var 2 * .var 0) * .var 1 + (1 - (1 - .var 2 * .var 0))) -
      (1 - .var 2 * .var 0) * .var 1 * ((1 - .var 2 * .var 0) * (1 - .var 2 * .var 0) * .var 1) * (P (.var 1) (.var 2) * P (.var 1) (.var 2)) *
        U (1 - .var 2 * .var 0) (.var 1) (.var 3)]) (by decide +kernel) ?_
  simp [row18, U, S, P, Expr.val, V5.at] at h h1 h2 hc ⊢
  exact ⟨h, h1, h2, hc⟩
end
end Low

/-! ### From the rows to the certificates -/

namespace SysLt
variable {h k l m r f δ N M L x w : ℝ} (H : SysLt h k l m r f δ N M L x w)
include H

theorem k_pos : 0 < k := H.hh.trans H.hhk

theorem m_pos : 0 < m := H.hl.trans H.lm

theorem E_pos : 0 < 1 - (k - m) := by linarith [H.m_pos, H.k1]

theorem X_pos : 0 < m * x + (1 - k) * w :=
  add_pos (mul_pos H.m_pos (H.hw.trans_le H.wx)) (mul_pos (sub_pos.2 H.k1) H.hw)

theorem N_pos : 0 < N := H.hM.trans_le H.MN

theorem MN' : M < N := by
  have h1 : 0 < h * (L - M) := (mul_pos H.hδ H.hw).trans_le H.OY
  have h2 : 0 ≤ (x - w) * (w + l * x) := mul_nonneg (sub_nonneg.2 H.wx) (by linarith [H.hw, mul_pos H.hl (H.hw.trans_le H.wx)])
  exact sub_pos.1 (pos_of_mul_pos_right (by linarith [H.ZV, pos_of_mul_pos_right h1 H.hh.le] : 0 < l * (N - M)) H.hl.le)

/-- From the rows of `A` on `Z` and of `O` on `A`. -/
theorem row_m : m * ((k - m + l) * (m * N + (1 - k) * M)) ≤ k * (1 - (k - m)) * ((1 - δ + f) * w) := by
  linarith [mul_le_mul_of_nonneg_left H.AXAZ H.D_pos.le, mul_nonneg (mul_nonneg H.k_pos.le H.G) (sub_nonneg.2 H.ML),
    mul_le_mul_of_nonneg_left H.OA (mul_pos H.k_pos H.E_pos).le]

/-- A lower bound for `h + l`. -/
theorem H_ge : m * (k + l) * (m * x + (1 - k) * w) ≤ k * (1 - (k - m)) * (h + l) * w := by
  have hm := H.m_pos
  have hhl : 0 < h + l := add_pos H.hh H.hl
  have h1 : h * (k + l) * (1 - δ + f) ≤ (h + l) * (k * (1 - δ) + h * f) := by
    linarith [mul_nonneg (sub_pos.2 H.hhk).le (sub_pos.2 H.b).le]
  refine le_of_mul_le_mul_left ?_ (mul_pos H.hh H.B0_pos)
  linarith [mul_le_mul_of_nonneg_right h1 (mul_pos hm H.X_pos).le, mul_le_mul_of_nonneg_left H.AZ (mul_pos hm hhl).le,
    mul_le_mul_of_nonneg_left H.row_m (mul_pos H.hh hhl).le]

theorem mx_le : m * x ≤ k * w := by
  have hm := H.m_pos
  have hk := H.k_pos
  refine le_of_mul_le_mul_left ?_ (mul_pos hm (add_pos hk H.hl))
  linarith [H.H_ge, mul_nonneg H.G (mul_pos hk H.hw).le, mul_pos (mul_pos hm H.hw) (mul_pos H.hl (sub_pos.2 H.k1))]

theorem AZ' : k * (1 - δ + h * f) * (m * x + (1 - k) * w) ≤ h * (k - m + l) * (m * N + (1 - k) * M) :=
  (mul_le_mul_of_nonneg_right (by linarith [mul_pos (mul_pos H.hh H.hf) (sub_pos.2 H.k1)]) H.X_pos.le).trans H.AZ

theorem red : Red (k * (1 + l)) h k l m r f δ N M L x w :=
  { H.toSys with
    E_pos := H.E_pos, c_pos := mul_pos H.k_pos (by linarith [H.hl])
    AZc := by linarith [mul_le_mul_of_nonneg_left H.AZ' (show 0 ≤ 1 + l by linarith [H.hl])] }

/-- `(w + l x) (m x + n w) ≤ l B₀ w (1 - d) / (m S)` -/
theorem T_le : m * (1 + l) * ((w + l * x) * (m * x + (1 - k) * w)) ≤ l * (1 - (k - m)) * ((1 - δ + f) * w) := by
  have h1 : m * ((1 - δ + h * f) * (m * x + (1 - k) * w)) ≤ h * (1 - (k - m)) * ((1 - δ + f) * w) := by
    refine le_of_mul_le_mul_left ?_ H.k_pos
    linarith [mul_le_mul_of_nonneg_left H.AZ' H.m_pos.le, mul_le_mul_of_nonneg_left H.row_m H.hh.le]
  refine le_of_mul_le_mul_left ?_ H.hh
  linarith [mul_le_mul_of_nonneg_left h1 H.hl.le, mul_le_mul_of_nonneg_right H.H0 (mul_pos H.m_pos H.X_pos).le]

theorem Sw_le : (1 + l) * w ≤ w + l * x := by linarith [mul_le_mul_of_nonneg_left H.wx H.hl.le]

theorem Ew_le : (1 - (k - m)) * w ≤ m * x + (1 - k) * w := by linarith [mul_le_mul_of_nonneg_left H.wx H.m_pos.le]

theorem T_le' : m * (1 + l) ^ 2 * w ≤ l * (1 - δ + f) := by
  have hE := mul_pos H.E_pos H.hw
  have hS : 0 < 1 + l := by linarith [H.hl]
  have h1 := mul_le_mul H.Sw_le H.Ew_le hE.le ((mul_pos hS H.hw).trans_le H.Sw_le).le
  refine le_of_mul_le_mul_left ?_ hE
  linarith [H.T_le, mul_le_mul_of_nonneg_left h1 (mul_pos H.m_pos hS).le]

theorem sq_le : k * (1 + l) * ((w + l * x) * (m * x + (1 - k) * w)) ≤ l * ((k - m + l) * (m * N + (1 - k) * M)) := by
  refine le_of_mul_le_mul_left ?_ H.hh
  linarith [mul_le_mul_of_nonneg_left H.AZ' H.hl.le, mul_le_mul_of_nonneg_right H.H0 (mul_pos H.k_pos H.X_pos).le]

theorem far : m * (m * N) + m * (1 - k - k) * M ≤ k * (1 - k) * (M + l * (N - M)) := by
  have h2 : 0 ≤ (x - w) * (w + l * x) := mul_nonneg (sub_nonneg.2 H.wx) (by linarith [H.hw, mul_pos H.hl (H.hw.trans_le H.wx)])
  linarith [H.AXAZ, mul_le_mul_of_nonneg_left (show L ≤ M + l * (N - M) by linarith [H.ZV]) (mul_pos H.k_pos (sub_pos.2 H.k1)).le]

/-- `d < M / N`. -/
theorem d_lt : (k - m) * N < M := by
  by_contra! hc
  have hk := H.k_pos
  have hh := H.hh
  have hw := H.hw
  have hM := H.hM
  have hN := H.N_pos
  have hE := H.E_pos
  have hD := H.D_pos
  have hn := sub_pos.2 H.k1
  have hS : 0 < 1 + l := by linarith [H.hl]
  have hΔ := sub_pos.2 H.MN'
  have hη := sub_nonneg.2 H.wx
  -- the rows of `Q` and `O`, at the largest `r`
  have h1 : N * (δ * w + (k - h) * (L - M)) ≤ w * (w * N - x * M) := by
    linarith only [mul_le_mul_of_nonneg_left (H.OA.trans (by linarith [H.CP] : _ ≤ (l + r) * M + w * (w - r * x) - δ * w)) hN.le,
      mul_le_mul_of_nonneg_right H.rN (sub_pos.2 H.xw).le, mul_le_mul_of_nonneg_right hc hM.le]
  have h2 : N * k * δ ≤ h * (w * N - x * M) := by
    refine le_of_mul_le_mul_left ?_ hw
    linarith [mul_le_mul_of_nonneg_left h1 hh.le, mul_le_mul_of_nonneg_left H.OY (mul_pos hN (sub_pos.2 H.hhk)).le]
  have hx : 0 < w * N - x * M := pos_of_mul_pos_right ((mul_pos (mul_pos hN hk) H.hδ).trans_le h2) hh.le
  -- the row at `E`
  have h3 : k * N * (h * ((1 + l) * (N - M))) ≤ (1 - δ + h * f) * (k * N * (x - w) + (w * N - x * M)) := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [mul_le_mul_of_nonneg_left H.XV (mul_pos hk hN).le, mul_le_mul_of_nonneg_left h2 H.H0_pos.le]
  have hY : 0 < k * N * (x - w) + (w * N - x * M) := add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos hk hN).le hη) hx
  have h4 : k * N * ((1 + l) * (N - M)) * (k * (m * x + (1 - k) * w)) ≤
      (k - m + l) * (m * N + (1 - k) * M) * (k * N * (x - w) + (w * N - x * M)) := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [mul_le_mul_of_nonneg_right h3 (mul_pos hk H.X_pos).le, mul_le_mul_of_nonneg_right H.AZ' hY.le]
  -- it is linear in `x`, and false at `x = w` and at `x = w N / M`
  have hDk : k - m + l < k * (1 + l) := by linarith [H.lm, mul_pos H.hl hk]
  have hU : m * N + (1 - k) * M ≤ k * (1 - (k - m)) * N := by linarith [mul_le_mul_of_nonneg_left hc hn.le]
  have hU0 := H.red.U_pos
  have a1 : (k - m + l) * (m * N + (1 - k) * M) < k * (1 + l) * (k * (1 - (k - m)) * N) :=
    (mul_le_mul_of_nonneg_left hU hD.le).trans_lt (mul_lt_mul_of_pos_right hDk (mul_pos (mul_pos hk hE) hN))
  have a2 := mul_pos (mul_pos (mul_pos hw hΔ) (sub_pos.2 a1)) hx
  have a3 := mul_nonneg (mul_pos (mul_pos (mul_pos hw hN) (mul_pos hU0 hk)) (mul_pos hΔ (sub_pos.2 hDk))).le hη
  linarith [mul_le_mul_of_nonneg_right h4 (mul_pos hw hΔ).le]

/-- The row (18): an upper bound for `n` in terms of `w / B₀`. -/
theorem row18 : k * ((1 - k) * (k - m + l) * (1 - δ + f - (1 + l) * w)) ≤
    ((k - m) * (1 + l) - (1 - k) * (k - m + l)) * (k * (1 + l) - m * (k - m + l)) * w := by
  have hk := H.k_pos
  have hm := H.m_pos
  have hl := H.hl
  have hw := H.hw
  have hE := H.E_pos
  have hD := H.D_pos
  have hn := sub_pos.2 H.k1
  have hB := H.B0_pos
  have hS : 0 < 1 + l := by linarith
  have hη := sub_nonneg.2 H.wx
  have hmD := mul_pos hm hD
  have hd := sub_pos.2 H.m_lt
  -- the ratio of the two products in the row
  have h1 : m * (k - m + l) * ((1 + l) * M + (h + l) * (N - M)) ≤ k * (1 + l) * ((1 - δ + f) * w) := by
    refine le_of_mul_le_mul_left ?_ hE
    linarith [mul_le_mul_of_nonneg_left H.row_m hS.le, mul_nonneg (mul_nonneg hmD.le H.G) (sub_nonneg.2 H.MN)]
  have h2 : m * (k - m + l) * ((1 - k) * (1 - δ + f - (1 + l) * w)) ≤
      (m * (1 - h) - (1 - k) * (h + l)) * (k * (1 + l) * w - m * (k - m + l) * x) + m * (k - m + l) * ((1 - k) * ((h + l) * (x - w))) := by
    refine le_of_mul_le_mul_left ?_ hB
    linarith only [mul_le_mul_of_nonneg_left H.W18 hmD.le, mul_le_mul_of_nonneg_left h1 H.G]
  have hQ : (k - m + l) * (1 - m) ≤ k * (1 + l) - m * (k - m + l) := by linarith [H.lm, mul_pos hl hk]
  have hm1 : m < 1 := H.m_lt.trans H.k1
  have hQ0 : 0 < k * (1 + l) - m * (k - m + l) := (mul_pos hD (sub_pos.2 hm1)).trans_le hQ
  have h3 : k * (k - m + l) * ((1 - k) * (h + l)) ≤ m * (k + l) * (k * (1 + l) - m * (k - m + l)) := by
    refine le_of_mul_le_mul_left ?_ hE
    have a1 : k * (1 + l) ≤ k + l := by linarith [mul_pos hl hn]
    have a2 : (1 - k) * (k - m + l) ≤ (1 - (k - m)) * (k * (1 + l) - m * (k - m + l)) := by
      linarith [mul_le_mul_of_nonneg_left hQ hE.le, mul_pos (mul_pos hm hd) hD]
    linarith [mul_nonneg (mul_pos (mul_pos hk hD) hn).le H.G, mul_le_mul_of_nonneg_right a1 (mul_pos hm (mul_pos hn hD)).le,
      mul_le_mul_of_nonneg_left a2 (mul_pos hm (add_pos hk hl)).le]
  refine le_of_mul_le_mul_left ?_ hm
  linarith [mul_le_mul_of_nonneg_left h2 hk.le, mul_le_mul_of_nonneg_right H.H_ge hQ0.le, mul_nonneg (mul_nonneg (mul_pos hk hmD).le H.G) hη,
    mul_le_mul_of_nonneg_right h3 (mul_nonneg hm.le hη)]

/-- `row18` with `T_le'`. -/
theorem quad_row : (1 - k) * m * (k * (k - m + l) * (1 + l) ^ 2 - l * (k - m + l) ^ 2) ≤
    l * ((k - m) * (1 + l) * (k * (1 + l) - m * (k - m + l))) := by
  refine le_of_mul_le_mul_right ?_ H.hw
  linarith [mul_le_mul_of_nonneg_left H.row18 H.hl.le, mul_le_mul_of_nonneg_left H.T_le' (mul_pos (mul_pos H.k_pos (sub_pos.2 H.k1)) H.D_pos).le]

theorem nm_le : (1 - k) * m ≤ l := by
  by_contra! hc
  have hk := H.k_pos
  have hl := H.hl
  have hD := H.D_pos
  have hS : 0 < 1 + l := by linarith
  have hd := sub_pos.2 H.m_lt
  have h1 : l * (k - m + l) ^ 2 ≤ l * k * (1 + l) ^ 2 := by
    have : (k - m + l) * (k - m + l) ≤ k * (1 + l) * (1 + l) :=
      mul_le_mul (by linarith [H.lm, mul_pos hl hk]) (by linarith [H.lm, H.k1]) hD.le (mul_pos hk hS).le
    linarith [mul_le_mul_of_nonneg_left this hl.le]
  have h2 : (k - m) * (1 + l) * (k * (1 + l) - m * (k - m + l)) + (k - m) * (1 + l) * (m * (k - m + l)) ≤
      k * (k - m + l) * (1 + l) ^ 2 - l * (k - m + l) ^ 2 := by linarith
  have h3 := mul_pos (mul_pos hd hS) (mul_pos H.m_pos hD)
  have h4 : 0 < k * (k - m + l) * (1 + l) ^ 2 - l * (k - m + l) ^ 2 := by
    have : 0 < (k - m) * (1 + l) * (k * (1 + l)) := mul_pos (mul_pos hd hS) (mul_pos hk hS)
    linarith
  linarith [H.quad_row, mul_lt_mul_of_pos_right hc h4, mul_le_mul_of_nonneg_left h2 hl.le, mul_pos hl h3]

theorem w_sq_le : (1 - δ + f) * w * (m - l) ≤ (l + r) * M * m := by
  have h1 : m * w ≤ l * (1 - δ + f) := by
    have : m * w * 1 ≤ m * w * (1 + l) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [H.hl]) (mul_pos H.m_pos H.hw).le
    linarith [H.T_le']
  have h2 : (1 - δ + f) * w ≤ (l + r) * M + w ^ 2 := by linarith [H.CP, mul_pos H.hδ H.hw, mul_pos H.hw (mul_pos H.hr (H.hw.trans_le H.wx))]
  linarith [mul_le_mul_of_nonneg_right h1 H.hw.le, mul_le_mul_of_nonneg_right h2 H.m_pos.le]

theorem AX_le (h2 : 2 * l ≤ m) : 4 * (l * (k * M - (m - l) * N)) ≤ ((k - m + 2 * l) * w) ^ 2 := by
  refine H.AX.trans (pow_le_pow_left₀ ?_ ?_ 2)
  · linarith [H.mx_le, mul_pos H.hl (H.hw.trans_le H.wx)]
  · linarith [mul_le_mul_of_nonneg_left H.wx (sub_nonneg.2 h2)]

/-- `N` isn't close to `M`, if the letters satisfy `Low.NM`. -/
theorem NM_lt (h2 : 2 * l ≤ m) (hc : 0 < 4 * k * (m * (1 + l) ^ 2 - (1 - (k - m)) ^ 2) - (k - m + 2 * l) ^ 2 * m * (1 + l)) :
    (1 - (k - m)) * (k - m + l) * (m * N + (1 - k) * M) < (1 + l) * (k * (1 + l)) * m * (N - M) := by
  by_contra! h
  have hE := H.E_pos
  have hD := H.D_pos
  have hS : 0 < 1 + l := by linarith [H.hl]
  have hU : m * N + (1 - k) * M ≤ (1 - (k - m)) * N := by linarith [mul_le_mul_of_nonneg_left H.MN (sub_pos.2 H.k1).le]
  have a1 := H.red.weak_row (H.AX_le h2)
  have a2 := mul_le_mul_of_nonneg_left hU (mul_nonneg (sq_nonneg (k - m + 2 * l)) hD.le)
  have a3 := mul_le_mul_of_nonneg_left hU (mul_pos hE hD).le
  have a4 := mul_le_mul_of_nonneg_left (a1.trans a2) (mul_pos H.m_pos hS).le
  have a5 := mul_pos (mul_pos (mul_pos hE hD) H.N_pos) hc
  linarith only [a4, a5, mul_le_mul_of_nonneg_left (h.trans a3) (mul_pos (mul_pos (show (0 : ℝ) < 4 by norm_num) H.k_pos) hE).le]

/-- A row that is linear in `M`, `N` at a lower bound `y` of `M / N`. -/
theorem at_y {p A y : ℝ} (hp : 0 ≤ p) (hy0 : 0 ≤ y) (hy : y * N ≤ M) (h : 4 * (k * M - (m - l) * N) * p ≤ A * (m * N + (1 - k) * M)) :
    4 * (k * y - (m - l)) * p ≤ A * (m + (1 - k) * y) := by
  have hn := sub_pos.2 H.k1
  have hm := H.m_pos
  refine le_of_mul_le_mul_right ?_ H.red.U_pos
  have a1 := mul_le_mul_of_nonneg_right h (add_pos_of_pos_of_nonneg hm (mul_nonneg hn.le hy0)).le
  have a2 := mul_nonneg (mul_nonneg (add_pos (mul_pos H.k_pos hm) (mul_pos hn (sub_pos.2 H.lm))).le (sub_nonneg.2 hy)) hp
  linarith

/-- `row18` with `w_le`. -/
theorem row18' (hw : (1 + l) * (k * (1 + l) * (1 - (k - m))) * M * w ≤ l * (k - m + l) * (m * N + (1 - k) * M) * (1 - δ + f)) :
    k * ((1 - k) * (k - m + l) * (k * (1 + l) ^ 2 * (1 - (k - m)) * M - (1 + l) * (l * (k - m + l) * (m * N + (1 - k) * M)))) ≤
      ((k - m) * (1 + l) - (1 - k) * (k - m + l)) * (k * (1 + l) - m * (k - m + l)) * (l * (k - m + l) * (m * N + (1 - k) * M)) := by
  refine le_of_mul_le_mul_right ?_ H.hw
  linarith only [mul_le_mul_of_nonneg_right H.row18 (mul_pos (mul_pos H.hl H.D_pos) H.red.U_pos).le,
    mul_le_mul_of_nonneg_left hw (mul_pos (mul_pos H.k_pos (sub_pos.2 H.k1)) H.D_pos).le]

/-- The numbers in the unit interval. -/
theorem box : ∃ s t z y : ℝ, l = k * t * z ∧ m = k * t ∧ k = 1 - z * s ∧ M = y * N ∧
    (0 ≤ s ∧ s ≤ 1) ∧ (0 < t ∧ t < 1) ∧ (0 < z ∧ z ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) := by
  have hk := H.k_pos
  have hm := H.m_pos
  have hl := H.hl
  have hN := H.N_pos
  have hz := div_pos hl hm
  refine ⟨(1 - k) / (l / m), m / k, l / m, M / N, ?_, ?_, ?_, ?_, ⟨div_nonneg (sub_pos.2 H.k1).le hz.le, ?_⟩, ⟨div_pos hm hk, (div_lt_one hk).2 H.m_lt⟩,
    ⟨hz, (div_le_one hm).2 H.lm.le⟩, ⟨div_nonneg H.hM.le hN.le, (div_le_one hN).2 H.MN⟩⟩
  · field_simp
  · field_simp
  · field_simp; ring
  · field_simp
  · rw [div_le_one hz, le_div_iff₀ hm]; exact H.nm_le

theorem h_ge : m * (k + l) ≤ k * (h + l) := by
  refine le_of_mul_le_mul_left ?_ (mul_pos H.E_pos H.hw)
  linarith [H.H_ge, mul_le_mul_of_nonneg_left H.Ew_le (mul_pos H.m_pos (add_pos H.k_pos H.hl)).le]

/-- **The ranges for `k < 1`.** -/
theorem ranges : l < 1 / 25 ∧ l < 79 / 1000 * r ∧ 24 / 25 < k ∧ 48 / 100 * k < m ∧ 286 * w < 10 * (1 - δ + f) ∧
    x * (k * w - (m - l) * x) < k * M - (m - l) * N := by
  obtain ⟨s, t, z, y, rfl, rfl, hs, rfl, bs, bt, bz, by'⟩ := H.box
  have hk := H.k_pos
  have hN := H.N_pos
  have hw := H.hw
  have hn : 1 - k = z * s := by linarith
  have hkz := mul_pos (mul_pos (pow_pos hk 3) bt.1) bz.1
  have hl := H.hl
  have hS : 0 < 1 + k * t * z := by linarith
  have quad : Low.quad k s t z ≤ 0 := by
    have h := H.quad_row
    rw [hn] at h
    refine nonpos_of_mul_nonpos_right (a := k ^ 3 * t * z) ?_ hkz
    unfold Low.quad Low.S Low.P; linarith
  have far : Low.far k t z y ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := k * N) ?_ (mul_pos hk hN)
    unfold Low.far; linarith [H.far]
  have dy : k * (1 - t) - y ≤ 0 := by
    linarith [lt_of_mul_lt_mul_right (by linarith [H.d_lt] : (k - k * t) * N < y * N) hN.le]
  -- `2 l ≤ m`
  have hz1 : z < 12 / 25 := by
    obtain ⟨u, hu⟩ : ∃ u, t * x = w * u := ⟨t * x / w, by field_simp⟩
    have htu : t ≤ u := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left H.wx bt.1.le] : w * t ≤ w * u) hw
    have hu1 : u ≤ 1 := le_of_mul_le_mul_left (by linarith [H.mx_le, congrArg (k * ·) hu] : k * w * u ≤ k * w * 1) (mul_pos hk hw)
    refine Low.z_lt hs bs bt bz by' ⟨bt.1.le.trans htu, hu1⟩ htu ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, quad, far, dy⟩
    have a1 := H.AX
    have a2 := H.sq_le
    have e1 : k * w - (k * t - k * t * z - k * t * z) * x = k * w * (1 + (2 * z - 1) * u) := by linear_combination (-k * (1 - 2 * z)) * hu
    have e2 : (w + k * t * z * x) * (k * t * x + (1 - k) * w) = w ^ 2 * ((k * u + (1 - k)) * (1 + z * (k * u))) := by
      rw [show k * t * z * x = k * z * (t * x) by ring, show k * t * x = k * (t * x) by ring, hu]; ring
    rw [e1] at a1
    rw [e2] at a2
    have hp : 0 < k * (1 + k * t * z) * ((k * u + (1 - k)) * (1 + z * (k * u))) := by
      have := bt.1.trans_le htu
      have := H.k1
      have := bz.1
      have : 0 < 1 - k := by linarith
      positivity
    have a3 := mul_le_mul_of_nonneg_right a1 hp.le
    have a4 := mul_le_mul_of_nonneg_left a2 (mul_nonneg (sq_nonneg k) (sq_nonneg (1 + (2 * z - 1) * u)))
    refine nonpos_of_mul_nonpos_right (a := k ^ 3 * t * z * N) ?_ (mul_pos hkz hN)
    unfold Low.motion Low.S Low.P Low.U; linarith
  have h2 : 2 * (k * t * z) ≤ k * t := by linarith [mul_le_mul_of_nonneg_left hz1.le H.m_pos.le, H.m_pos]
  have hA := H.AX_le h2
  -- `N` isn't close to `M`
  have hNM := Low.NM hs bs bt bz by' by' (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, quad, dy, by linarith⟩
    refine nonpos_of_mul_nonpos_right (a := k * N) ?_ (mul_pos hk hN)
    unfold Low.weak Low.A Low.S Low.P Low.U; linarith [H.red.weak_row hA])
  have hwl := H.red.w_le H.δ_lt (H.NM_lt h2 (by unfold Low.S at hNM; linarith))
  have h1z : 0 < 1 - z := by linarith
  have hq : (1 - δ + f) * w * (1 - z) ≤ (k * t * z + r) * (y * N) := by
    refine le_of_mul_le_mul_left ?_ H.m_pos; linarith [H.w_sq_le]
  have hst : ∀ y' : ℝ, 0 ≤ y' → y' * N ≤ y * N → Low.strong k t z y' r ≤ 0 := fun y' h0 h1 => by
    have a1 := H.at_y (mul_pos (mul_pos hS (mul_pos H.red.c_pos H.E_pos)) h1z).le h0 h1
      (A := (k - k * t + 2 * (k * t * z)) ^ 2 * (k - k * t + k * t * z) * (k * t * z + r)) (by
        have := mul_le_mul_of_nonneg_right (H.red.strong_row hA hwl (q := (k * t * z + r) / (1 - z))
          (by rw [div_mul_eq_mul_div, le_div_iff₀ h1z]; exact hq)) h1z.le
        have e : (k * t * z + r) / (1 - z) * (1 - z) = k * t * z + r := div_mul_cancel₀ _ h1z.ne'
        linarith [congrArg ((k - k * t + 2 * (k * t * z)) ^ 2 * (k - k * t + k * t * z) * (k * t * (N) + (1 - k) * (y * N)) * ·) e])
    refine nonpos_of_mul_nonpos_right (a := k) ?_ hk
    unfold Low.strong Low.A Low.S Low.P Low.U; linarith
  have r18 : Low.row18 k s t z y ≤ 0 := by
    have h := H.row18' hwl
    have hP : 0 < Low.P t z := by unfold Low.P; linarith only [mul_pos bt.1 bz.1, bt.2]
    refine nonpos_of_mul_nonpos_right (a := k ^ 3 * z * Low.P t z * N) ?_ (mul_pos (mul_pos (mul_pos (pow_pos hk 3) bz.1) hP) hN)
    have e := congrArg (k * ((k - k * t + k * t * z) * (k * (1 + k * t * z) ^ 2 * (1 - (k - k * t)) * (y * N) -
      (1 + k * t * z) * (k * t * z * (k - k * t + k * t * z) * (k * t * N + (1 - k) * (y * N))))) * ·) hn
    unfold Low.row18 Low.S Low.P Low.U; linarith
  obtain ⟨g1, g2, g3, g4, g5⟩ := Low.ranges hs bs bt bz by' ⟨H.hr.le, H.r1.le⟩ (by
    simp only [Low.rows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hst y by'.1 le_rfl, hst r H.hr.le H.rN, r18, far, dy, ?_, by linarith⟩
    refine nonpos_of_mul_nonpos_right (a := y * N) ?_ H.hM
    unfold Low.P; linarith [mul_le_mul_of_nonneg_right H.OA' h1z.le])
  have g6 : 48 / 100 * k < k * t := by linarith only [mul_lt_mul_of_pos_left g1 hk]
  refine ⟨g3, g4, by linarith only [g2], g6, ?_, ?_⟩
  · have hp : 0 < (1 + k * t * z) * (k * (1 + k * t * z) * (1 - (k - k * t))) * (y * N) := mul_pos (mul_pos hS (mul_pos H.red.c_pos H.E_pos)) H.hM
    refine lt_of_mul_lt_mul_left ?_ hp.le
    have a1 := mul_lt_mul_of_pos_right g5 (mul_pos hN H.B0_pos)
    unfold Low.P Low.U Low.S at a1
    linarith only [hwl, a1]
  · have hz10 : z ≤ 1 / 10 := by
      by_contra! hc
      have := mul_lt_mul_of_pos_left hc H.m_pos
      linarith only [hl, g2, g3, g6, this]
    have a1 := mul_lt_mul_of_pos_right (Low.A_pos hs bs bt bz by' by' r18 hz10 g1.le) (mul_pos bz.1 hN)
    have hp : 0 < k * (1 + k * t * z) ^ 2 * (1 - (k - k * t)) := mul_pos (mul_pos hk (pow_pos hS 2)) H.E_pos
    -- the side of `x`
    have b1 : x * (k * w - (k * t - k * t * z) * x) * (1 - (k - k * t)) ≤ (k - k * t + k * t * z) * w * (k * t * x + (1 - k) * w) := by
      have c1 : (k - k * t + k * t * z) * (1 - k) ≤ (1 - (k - k * t)) * (k * t - k * t * z) := by
        have d1 : (k - k * t + k * t * z) * (1 - k) ≤ 1 * (1 / 25) := mul_le_mul
          (by linarith only [hl, g3, g6, H.k1]) g2.le (sub_pos.2 H.k1).le zero_le_one
        have d2 : 4 / 10 * (4 / 10) ≤ (1 - (k - k * t)) * (k * t - k * t * z) := mul_le_mul (by linarith only [hl, g3, g6, H.k1])
          (by linarith only [hl, g2, g3, g6]) (by norm_num) H.E_pos.le
        linarith only [hl, g3, d1, d2]
      have hη := sub_nonneg.2 H.wx
      linarith only [mul_le_mul_of_nonneg_right c1 (mul_nonneg hη hw.le),
        mul_nonneg (mul_pos H.E_pos (sub_pos.2 H.lm)).le (mul_self_nonneg (x - w))]
    have b2 : x * (k * w - (k * t - k * t * z) * x) * (k * (1 + k * t * z) ^ 2 * (1 - (k - k * t))) ≤
        k * t * z * (k - k * t + k * t * z) ^ 2 * (k * t * N + (1 - k) * (y * N)) := by
      have c1 := mul_le_mul_of_nonneg_right H.Sw_le (mul_pos (mul_pos H.D_pos H.red.c_pos) H.X_pos).le
      linarith only [c1, mul_le_mul_of_nonneg_left b1 (mul_pos H.red.c_pos hS).le, mul_le_mul_of_nonneg_left H.sq_le H.D_pos.le]
    refine lt_of_mul_lt_mul_right (b2.trans_lt ?_) hp.le
    -- the row `far`
    have c1 : k * t * z * (k * t) * N - (1 - k) * ((k - k * t) * (y * N) + k * (k * t * z) * (N - y * N)) ≤ k * t * (k * (y * N) - (k * t - k * t * z) * N) := by
      linarith only [H.far]
    have c2 := mul_le_mul_of_nonneg_right c1 (mul_pos (pow_pos hS 2) H.E_pos).le
    have e := congrArg (((k - k * t) * (y * N) + k * (k * t * z) * (N - y * N)) * ((1 + k * t * z) ^ 2 * (1 - (k - k * t))) * ·) hn
    unfold Low.P Low.U Low.S at a1
    refine lt_of_mul_lt_mul_left (a := t) ?_ bt.1.le
    linarith only [a1, c2, e]

end SysLt

end Minimality.H29.Ranges
