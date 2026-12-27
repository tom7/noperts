module

public import Minimality.BoxCert
public import Minimality.Type29.G10Core

/-!
# Type 29: on the main side with `1 ≤ k` the solid is a needle

With `m = g l` and `d = k - m` the rows give two bounds for `w = F·P` against `N = F·F` and `M = F·P`, and with the row of `A` they give inequalities between
`d`, `k - 1`, `l`, `r` alone: `weak_row`, and after the rows at `E` and on the line of the facets 035 and 234 also `strong_row`. Certificates
(`BoxCert.Tree.sound`, made by `search/box-certificate/type29-needle.cc`) show that `l` is small (`ranges`).
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.Ranges

open BoxCert Compact.Local

/-- The rows, with `m = g l`; `q = m - l`, `d = k - m` and `n = 1 - k` are written out. -/
structure Sys (h k l m r f δ N M L x w : ℝ) : Prop where
  hh : 0 < h
  h1 : h ≤ 1
  hhk : h < k
  hl : 0 < l
  lm : l < m
  m_lt : m < k
  hr : 0 < r
  r1 : r < 1
  hf : 0 < f
  hδ : 0 < δ
  hw : 0 < w
  wx : w ≤ x
  hM : 0 < M
  ML : M ≤ L
  MN : M ≤ N
  rN : r * N ≤ M
  H0 : h * (1 + l) * (w + l * x) ≤ l * (1 - δ + h * f)
  b : h * f < l * (1 - δ)
  CP : (1 + f) * w ≤ (l + r) * M + w * (w - r * x)
  OA : (k - m + l) * M + (k - h) * (L - M) ≤ (1 - δ + f) * w
  OY : δ * w ≤ h * (L - M)
  ZV : L - M ≤ l * (N - M) - (x - w) * (w + l * x)
  AZ : (k * (1 - δ) + h * f) * (m * x + (1 - k) * w) ≤ h * (k - m + l) * (m * N + (1 - k) * M)
  XV : h * (h * (1 + l) * (N - M)) ≤ (1 - δ + h * f) * (h * (x - w) + δ)
  DG : δ < h * (1 + f) → (1 + l) * δ * M ≤ (L - M) * (h * (1 + f) - δ)

/-- With `0 < 1 - d` and a factor `c`, for which the row of `Z` has `H₀ = 1 - δ + h f` in place of `K₀ = k (1 - δ) + h f`. -/
structure Red (c h k l m r f δ N M L x w : ℝ) : Prop extends Sys h k l m r f δ N M L x w where
  E_pos : 0 < 1 - (k - m)
  c_pos : 0 < c
  AZc : c * (1 - δ + h * f) * (m * x + (1 - k) * w) ≤ (1 + l) * (h * (k - m + l) * (m * N + (1 - k) * M))

/-- The rows for `1 ≤ k`. -/
structure SysGe (h k l m r f J δ N M L x w : ℝ) : Prop extends Sys h k l m r f δ N M L x w where
  k1 : 1 ≤ k
  dr : k - m < r
  /-- `F` isn't parallel to `Y`. -/
  xN : x ^ 2 < N
  F : m * N ≤ k * M
  ν : l * x < f
  qJ : r * f < (m - l) * J
  QZ : r * x + J ≤ w
  rf : r * f < l
  far : k * (1 - (k - m) * (1 - δ)) ≤ h * (1 + (k - m) * f)
  AK : (k - 1) * (h * (1 + l)) < l * (k * (1 - h))
  AX : l * (k * M - (m - l) * N) ≤ f * (k * w - (m - l - l) * x - f)

/-! ### The certificates -/


section rows
variable {R : Type} [Add R] [Sub R] [Mul R] [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 9] [OfNat R 16] [OfNat R 20] [OfNat R 50] [OfNat R 53]
  [OfNat R 100] [OfNat R 200] [OfNat R 400]

/-- `m = 1 + v - d`, where `v = k - 1`. -/
def m (d v : R) : R := 1 + v - d
/-- `(d + 2 l)² (d + l)`. -/
def A (d l : R) : R := (d + 2 * l) * (d + 2 * l) * (d + l)

/-- `weak_row` for `M / N = m / k` and `M / N = d`, the row of `h`, and `l < m (1 - d)`. -/
def weak (d v l : R) : List R :=
  [ 4 * l * (1 + v) * (1 + v + l) * (1 - d) - A d l * m d v,
    4 * ((1 + v) * d + l - m d v) * (1 + v + l) * (1 - d) - A d l * (m d v - v * d),
    v * (1 - d) * (1 + 2 * l) - l * (d + l),
    l - m d v * (1 - d) ]

/-- `strong_row` for `M / N = m / k` and `M / N = r`, the row of `h`, and `d < r`; `l ≤ 3/50` and `d ≤ 53/100`. -/
def strong (d v l r : R) : List R :=
  [ 16 * l * (1 + v) * (1 + l) * (1 + v + l) * (1 - d) - A d l * m d v * (9 * l + 4 * r),
    16 * ((1 + v) * r + l - m d v) * (1 + l) * (1 + v + l) * (1 - d) - A d l * (m d v - v * r) * (9 * l + 4 * r),
    v * (1 - d) * (1 + 2 * l) - l * (d + l),
    d - r,
    50 * l - 3,
    100 * d - 53 ]
end rows

/-- The certificate for `weak_l`. -/
def treeL : Tree :=
  .split 0 (.split 2 (.split 2 (.split 2 (.leaf [216, 0, 54, 0, 5]) (.leaf [10, 0, 0, 0, 0])) (.leaf [4, 0, 0, 0, 0])) (.split 2 (.leaf [2, 0, 0, 7,
    0]) (.leaf [4, 0, 5, 37, 0]))) (.split 0 (.split 2 (.split 0 (.split 2 (.split 2 (.split 1 (.split 0 (.split 2 (.leaf [252, 48, 106, 0, 16]) (.leaf
    [90, 17, 38, 0, 0])) (.leaf [0, 10, 22, 0, 0])) (.leaf [0, 0, 8, 0, 0])) (.leaf [14, 5, 9, 0, 0])) (.split 2 (.leaf [40, 40, 88, 36, 0]) (.leaf
    [104, 23, 389, 736, 0]))) (.split 1 (.leaf [0, 117, 4, 0, 0]) (.split 2 (.leaf [0, 3, 8, 0, 0]) (.leaf [0, 62, 494, 539, 0])))) (.leaf [2, 0, 44,
    97, 0])) (.split 2 (.leaf [0, 188, 0, 174, 1]) (.leaf [0, 0, 0, 6, 0])))

/-- The certificate for `weak_d`. -/
def treeD : Tree :=
  .split 0 (.leaf [0, 0, 0, 0, 1]) (.split 0 (.split 2 (.split 0 (.split 2 (.split 2 (.split 1 (.split 0 (.split 0 (.leaf [110, 215, 618, 0, 14])
    (.leaf [30, 59, 170, 0, 0])) (.leaf [0, 5, 11, 0, 0])) (.leaf [0, 0, 3, 0, 0])) (.leaf [6, 2, 4, 0, 0])) (.split 2 (.leaf [13, 13, 28, 11, 0])
    (.leaf [49, 11, 181, 343, 0]))) (.split 1 (.leaf [0, 50, 2, 0, 0]) (.split 2 (.leaf [0, 1, 3, 0, 0]) (.leaf [0, 29, 231, 252, 0])))) (.leaf [1, 0,
    26, 54, 0])) (.split 2 (.leaf [0, 800, 0, 168, 0]) (.leaf [0, 0, 0, 2, 0])))

/-- The certificate for the first bound of `strong_l`. -/
def treeS : Tree :=
  .split 1 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 1 (.split 0 (.split 0 (.leaf [26, 0, 0, 0, 0, 0, 1]) (.split 0 (.leaf [76, 1, 25,
    0, 0, 0, 2]) (.split 3 (.leaf [126, 0, 55, 0, 0, 0, 2]) (.leaf [322, 16, 288, 0, 0, 0, 5])))) (.split 0 (.split 0 (.split 2 (.split 2 (.leaf [0, 0,
    0, 0, 0, 0, 1]) (.split 3 (.leaf [116, 0, 10, 159, 0, 0, 2]) (.leaf [550, 86, 820, 276, 0, 0, 9]))) (.leaf [188, 17, 247, 75, 0, 3, 0])) (.leaf [0,
    0, 0, 0, 0, 1, 0])) (.leaf [1, 1, 1, 1, 1, 1, 1]))) (.leaf [0, 0, 454, 0, 0, 1, 0])) (.leaf [0, 0, 237, 0, 0, 1, 0])) (.leaf [0, 0, 0, 0, 8, 0,
    0])) (.leaf [0, 0, 0, 0, 1, 0, 0])) (.leaf [0, 0, 0, 0, 1, 0, 0])) (.leaf [0, 0, 0, 0, 1, 0, 0])) (.leaf [0, 0, 157, 0, 6, 1, 0])

/-- The certificate for the second bound of `strong_l`. -/
def treeR : Tree :=
  .split 2 (.split 1 (.split 2 (.split 2 (.split 2 (.split 0 (.split 3 (.leaf [225, 0, 200, 62, 0, 0, 7]) (.leaf [279, 4, 193, 0, 0, 0, 8])) (.split 0
    (.split 0 (.split 2 (.split 1 (.split 0 (.split 3 (.leaf [62, 0, 30, 73, 0, 0, 2]) (.leaf [785, 79, 1172, 459, 0, 0, 25])) (.leaf [0, 0, 0, 0, 0,
    1, 0])) (.leaf [0, 0, 14, 0, 0, 0, 0])) (.leaf [298, 25, 437, 103, 0, 5, 0])) (.leaf [0, 0, 0, 0, 0, 1, 0])) (.leaf [1, 1, 1, 1, 1, 1, 1]))) (.leaf
    [0, 0, 0, 0, 8, 0, 0])) (.leaf [0, 0, 0, 0, 1, 0, 0])) (.leaf [0, 0, 0, 0, 1, 0, 0])) (.leaf [0, 0, 138, 0, 4, 1, 0])) (.leaf [0, 0, 0, 0, 1, 0,
    0])

variable {d v l r : ℝ}

/-- `Tree.sound` on the unit box. -/
theorem cert {g : List Expr} {p : Expr} {T : Tree} (h : T.check g p unit = true) (x : V5 ℝ) (hx : ∀ i : Fin 5, 0 ≤ x.at i ∧ x.at i ≤ 1) (hp : 0 < p.val x)
    (hg : ∀ a ∈ g, a.val x ≤ 0) : False :=
  (Tree.sound hg T unit h fun i => by have := hx i; fin_cases i <;> simpa [unit, V5.at] using this).not_gt hp

theorem weak_l (hd : 0 ≤ d ∧ d ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hl : 0 ≤ l ∧ l ≤ 1) (h : ∀ a ∈ weak d v l, a ≤ 0) : l < 3 / 50 := by
  by_contra! hc
  refine cert (g := weak (.var 0) (.var 1) (.var 2) ++ [3 - 50 * .var 2]) (p := 1) (T := treeL) (by decide +kernel) ⟨d, v, l, 0, 0⟩
    (fun i => by fin_cases i <;> simp [V5.at, *]) (by simp) ?_
  have h1 : 3 - 50 * l ≤ 0 := by linarith
  simpa [weak, A, m, Expr.val, V5.at, or_imp, forall_and, h1] using h

theorem weak_d (hd : 0 ≤ d ∧ d < 1) (hv : 0 ≤ v ∧ v ≤ 1) (hl : 0 ≤ l ∧ l ≤ 1) (h : ∀ a ∈ weak d v l, a ≤ 0) : d < 53 / 100 := by
  by_contra! hc
  have hd' := hd.2.le
  refine cert (g := weak (.var 0) (.var 1) (.var 2) ++ [53 - 100 * .var 0]) (p := 1 - .var 0) (T := treeD) (by decide +kernel) ⟨d, v, l, 0, 0⟩
    (fun i => by fin_cases i <;> simp [V5.at, *]) (by simpa [Expr.val, V5.at] using hd.2) ?_
  have h1 : 53 - 100 * d ≤ 0 := by linarith
  simpa [weak, A, m, Expr.val, V5.at, or_imp, forall_and, h1] using h

theorem strong_l (hd : 0 ≤ d ∧ d ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hl : 0 ≤ l ∧ l ≤ 1) (hr : 0 < r ∧ r ≤ 1) (h : ∀ a ∈ strong d v l r, a ≤ 0) :
    l < 9 / 400 ∧ l < 45 / 1000 * r := by
  have hr' := hr.1.le
  constructor <;> by_contra! hc
  · refine cert (g := strong (.var 0) (.var 1) (.var 2) (.var 3) ++ [9 - 400 * .var 2]) (p := 1) (T := treeS) (by decide +kernel) ⟨d, v, l, r, 0⟩
      (fun i => by fin_cases i <;> simp [V5.at, *]) (by simp) ?_
    have h1 : 9 - 400 * l ≤ 0 := by linarith
    simpa [strong, A, m, Expr.val, V5.at, or_imp, forall_and, h1] using h
  · refine cert (g := strong (.var 0) (.var 1) (.var 2) (.var 3) ++ [9 * .var 3 - 200 * .var 2]) (p := .var 3) (T := treeR) (by decide +kernel) ⟨d, v, l, r, 0⟩
      (fun i => by fin_cases i <;> simp [V5.at, *]) hr.1 ?_
    have h1 : 9 * r - 200 * l ≤ 0 := by linarith
    simpa [strong, A, m, Expr.val, V5.at, or_imp, forall_and, h1] using h

/-! ### Consequences of the rows -/

variable {c h k m f J δ N M L x w : ℝ}

theorem Sys.H0_pos (H : Sys h k l m r f δ N M L x w) : 0 < 1 - δ + h * f :=
  pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (mul_pos H.hh (by linarith [H.hl])) (by linarith [H.hw, mul_pos H.hl (H.hw.trans_le H.wx)])) H.H0) H.hl.le

theorem Sys.D_pos (H : Sys h k l m r f δ N M L x w) : 0 < k - m + l := by linarith [H.m_lt, H.hl]

theorem Sys.OA' (H : Sys h k l m r f δ N M L x w) : (k - m + l) * M ≤ (1 - δ + f) * w := by
  linarith [H.OA, mul_nonneg (sub_nonneg.2 H.hhk.le) (sub_nonneg.2 H.ML)]

theorem Sys.B0_pos (H : Sys h k l m r f δ N M L x w) : 0 < 1 - δ + f :=
  pos_of_mul_pos_left ((mul_pos H.D_pos H.hM).trans_le H.OA') H.hw.le

namespace Red
variable (H : Red c h k l m r f δ N M L x w)
include H

theorem U_pos : 0 < m * N + (1 - k) * M := by
  have h1 := mul_pos H.E_pos H.hM
  linarith [mul_le_mul_of_nonneg_left H.MN (H.hl.trans H.lm).le]

/-- `c (1 - d) w² ≤ l (d + l) (m N + n M)`. -/
theorem w_sq_le : w ^ 2 * (c * (1 - (k - m))) ≤ l * (k - m + l) * (m * N + (1 - k) * M) := by
  have hl := H.hl
  have hw := H.hw
  have hS : 0 < 1 + l := by linarith
  have h1 : (1 - (k - m)) * w ≤ m * x + (1 - k) * w := by linarith [mul_le_mul_of_nonneg_left H.wx (hl.trans H.lm).le]
  have h2 := (mul_le_mul_of_nonneg_left h1 (mul_pos H.c_pos H.H0_pos).le).trans H.AZc
  have h3 : h * (1 + l) * w ≤ l * (1 - δ + h * f) :=
    (mul_le_mul_of_nonneg_left (by linarith [mul_pos hl (hw.trans_le H.wx)]) (mul_pos H.hh hS).le).trans H.H0
  refine le_of_mul_le_mul_left ?_ (mul_pos H.hh hS)
  linarith [mul_le_mul_of_nonneg_left h2 hl.le, mul_le_mul_of_nonneg_right h3 (mul_pos (mul_pos H.c_pos H.E_pos) hw).le]

/-- **The first row between the letters.** -/
theorem weak_row (hA : 4 * (l * (k * M - (m - l) * N)) ≤ ((k - m + 2 * l) * w) ^ 2) :
    4 * (k * M - (m - l) * N) * (c * (1 - (k - m))) ≤ (k - m + 2 * l) ^ 2 * (k - m + l) * (m * N + (1 - k) * M) := by
  refine le_of_mul_le_mul_left ?_ H.hl
  linarith [mul_le_mul_of_nonneg_right hA (mul_pos H.c_pos H.E_pos).le, mul_le_mul_of_nonneg_left H.w_sq_le (sq_nonneg (k - m + 2 * l))]

/-- The rows at `E` and on the line of the facets 035 and 234 give a linear bound for `w`. -/
theorem w_le (hδ : δ < h * (1 + f)) (hNM : (1 - (k - m)) * (k - m + l) * (m * N + (1 - k) * M) < (1 + l) * c * m * (N - M)) :
    (1 + l) * (c * (1 - (k - m))) * M * w ≤ l * (k - m + l) * (m * N + (1 - k) * M) * (1 - δ + f) := by
  have hl := H.hl
  have hw := H.hw
  have hh := H.hh
  have hM := H.hM
  have hS : 0 < 1 + l := by linarith
  have hD := H.D_pos
  have hH := H.H0_pos
  have hη := sub_nonneg.2 H.wx
  have hU := H.U_pos
  have hB := H.B0_pos
  have hΔ : 0 < N - M :=
    pos_of_mul_pos_right ((mul_pos (mul_pos H.E_pos hD) hU).trans hNM) (mul_pos (mul_pos hS H.c_pos) (hl.trans H.lm)).le
  -- `(1 + l) δ M ≤ h B₀ (l (N - M) - (x - w) w)`
  have h1 : (1 + l) * δ * M ≤ h * (1 - δ + f) * (l * (N - M) - (x - w) * w) := by
    have a1 : h * (1 + f) - δ ≤ h * (1 - δ + f) := by linarith [mul_nonneg H.hδ.le (sub_nonneg.2 H.h1)]
    have a2 : L - M ≤ l * (N - M) - (x - w) * w := by linarith [H.ZV, mul_nonneg hη (mul_pos hl (hw.trans_le H.wx)).le]
    linarith [H.DG hδ, mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 H.ML), mul_le_mul_of_nonneg_left a2 (mul_pos hh hB).le]
  have h2 : (N - M) * (h * (1 + l) ^ 2 * M - (1 - δ + h * f) * (1 - δ + f) * l) ≤ (1 - δ + h * f) * ((x - w) * ((1 + l) * M - (1 - δ + f) * w)) := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [mul_le_mul_of_nonneg_right H.XV (mul_pos hS hM).le, mul_le_mul_of_nonneg_left h1 hH.le]
  have h3 : (x - w) * ((1 + l) * M - (1 - δ + f) * w) ≤ (x - w) * ((1 - (k - m)) * M) :=
    mul_le_mul_of_nonneg_left (by linarith [H.OA']) hη
  have h4 := mul_le_mul_of_nonneg_left H.AZc (mul_pos (mul_pos hS hM) hΔ).le
  have h5 := mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 hH.le)) (mul_pos hD hU).le
  have h6 := mul_le_mul_of_nonneg_left hNM.le (mul_nonneg hη hM.le)
  have h7 : (N - M) * ((1 + l) * (c * (1 - (k - m))) * M * w) ≤ (N - M) * (l * (k - m + l) * (m * N + (1 - k) * M) * (1 - δ + f)) := by
    refine le_of_mul_le_mul_left ?_ hH
    linarith [mul_le_mul_of_nonneg_left h6 hH.le]
  exact le_of_mul_le_mul_left h7 hΔ

/-- **The second row between the letters**, from the bound `w_le` and a bound `B₀ w ≤ q M`. -/
theorem strong_row {q : ℝ} (hA : 4 * (l * (k * M - (m - l) * N)) ≤ ((k - m + 2 * l) * w) ^ 2)
    (hw : (1 + l) * (c * (1 - (k - m))) * M * w ≤ l * (k - m + l) * (m * N + (1 - k) * M) * (1 - δ + f)) (hq : (1 - δ + f) * w ≤ q * M) :
    4 * (k * M - (m - l) * N) * ((1 + l) * (c * (1 - (k - m)))) ≤ (k - m + 2 * l) ^ 2 * (k - m + l) * q * (m * N + (1 - k) * M) := by
  have hl := H.hl
  have h3 := mul_le_mul_of_nonneg_left hw (mul_nonneg (sq_nonneg (k - m + 2 * l)) H.hw.le)
  have h4 := mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg (sq_nonneg (k - m + 2 * l)) (mul_pos hl H.D_pos).le) H.U_pos.le)
  have h5 := mul_le_mul_of_nonneg_right hA (mul_pos (mul_pos (show 0 < 1 + l by linarith) (mul_pos H.c_pos H.E_pos)) H.hM).le
  refine le_of_mul_le_mul_left ?_ (mul_pos hl H.hM)
  linarith

end Red

/-! ### The case `1 ≤ k` -/

namespace SysGe
variable (H : SysGe h k l m r f J δ N M L x w)
include H

/-- `l < m (1 - r)`. -/
theorem l_lt : l < m * (1 - r) := by
  have hq := sub_pos.2 H.lm
  have h1r := sub_pos.2 H.r1
  have hr := H.hr
  have hJ : J ≤ (1 - r) * x := by linarith [H.QZ, H.wx]
  have h1 : r * f * l < (m - l) * (1 - r) * f := by
    calc r * f * l < (m - l) * J * l := mul_lt_mul_of_pos_right H.qJ H.hl
      _ ≤ (m - l) * ((1 - r) * x) * l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hq.le) H.hl.le
      _ = (m - l) * (1 - r) * (l * x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H.ν.le (mul_pos hq h1r).le
  linarith [lt_of_mul_lt_mul_right (by linarith : r * l * f < (m - l) * (1 - r) * f) H.hf.le]

theorem l_lt' : l < m * (1 - (k - m)) :=
  H.l_lt.trans (mul_lt_mul_of_pos_left (by linarith [H.dr]) (H.hl.trans H.lm))

/-- `k (1 - d) ≤ h (1 + l)`. -/
theorem h_ge : k * (1 - (k - m)) ≤ h * (1 + l) := by
  have hd := sub_pos.2 H.m_lt
  have h1 := mul_nonneg (mul_nonneg (zero_le_one.trans H.k1) hd.le) H.hδ.le
  have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right H.dr.le H.hf.le).trans H.rf.le) H.hh.le
  linarith [H.far]

/-- An upper bound for `k - 1`. -/
theorem v_le : (k - 1) * (1 - (k - m)) * (1 + 2 * l) ≤ l * (k - m + l) := by
  have hv := sub_nonneg.2 H.k1
  have hk : 0 < k := by linarith [H.k1]
  have h1 : (k - 1) * (1 - (k - m)) ≤ l * (1 - h) := by
    refine le_of_mul_le_mul_left ?_ hk
    linarith [mul_le_mul_of_nonneg_left H.h_ge hv, H.AK]
  linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + l by linarith [H.hl]), mul_le_mul_of_nonneg_left H.h_ge H.hl.le]

theorem d_lt : 0 < 1 - (k - m) := by linarith [H.dr, H.r1]

/-- `(k - 1) l < 1 - d`. -/
theorem vl_lt : (k - 1) * l < 1 - (k - m) := by
  have hE := H.d_lt
  have h1 := H.l_lt'
  have h2 : (k - 1) * (1 + l) < m := by
    refine lt_of_mul_lt_mul_left ?_ hE.le
    linarith [H.v_le, mul_pos H.hl (mul_pos (sub_pos.2 H.m_lt) hE), mul_pos H.hl (sub_pos.2 h1)]
  linarith

theorem v_lt : k - 1 < 1 := by
  have hE := H.d_lt
  have h1 := mul_lt_mul_of_pos_right H.l_lt' H.D_pos
  have h2 : (k - 1) * (1 + 2 * l) < m * (k - m + l) := lt_of_mul_lt_mul_left (by linarith [H.v_le]) hE.le
  by_contra! hc
  have h3 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 - (k - m) + l by linarith [H.hl])
  linarith [mul_pos hE hE, mul_pos (sub_pos.2 H.m_lt) H.hl]

theorem U_le : k * (m * N + (1 - k) * M) ≤ m * N ∧ m * N + (1 - k) * M ≤ M := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left H.F (sub_nonneg.2 H.k1)]
  · linarith [H.F]

/-- The sign that the view on the line of the facets 035 and 234 needs. -/
theorem δ_lt : δ < h * (1 + f) := by
  by_contra! hc
  have hl := H.hl
  have hw := H.hw
  have hM := H.hM
  have hm := hl.trans H.lm
  have hz : 0 ≤ (x - w) * (w + l * x) := mul_nonneg (sub_nonneg.2 H.wx) (by linarith [mul_pos hl (hw.trans_le H.wx)])
  have h1 : (1 + f) * w ≤ l * (N - M) := by
    have := mul_le_mul_of_nonneg_right hc hw.le
    linarith [le_of_mul_le_mul_left (by linarith [H.OY] : h * ((1 + f) * w) ≤ h * (L - M)) H.hh, H.ZV]
  have hh1 := sub_nonneg.2 H.h1
  have h2 : (k - m + l) * M ≤ (1 - h) * (l * (N - M)) := by
    have a1 := mul_le_mul_of_nonneg_right (show 1 - δ + f ≤ (1 - h) * (1 + f) by linarith) hw.le
    linarith [H.OA', mul_le_mul_of_nonneg_left h1 hh1]
  have h3 : (k - m + l) * m ≤ (1 - h) * (l * k) := by
    refine le_of_mul_le_mul_right ?_ hM
    linarith [mul_le_mul_of_nonneg_right h2 hm.le, mul_le_mul_of_nonneg_left H.F (mul_nonneg hh1 hl.le), mul_nonneg (mul_nonneg hh1 hl.le) (mul_pos hM hm).le]
  have hk : 0 < k := by linarith [H.k1]
  have hS : 0 < 1 + l := by linarith
  have h4 : m * (1 + l) ≤ l * k := by
    refine le_of_mul_le_mul_left ?_ H.D_pos
    linarith [mul_le_mul_of_nonneg_right h3 hS.le, mul_le_mul_of_nonneg_left H.h_ge (mul_pos hl hk).le, mul_nonneg (mul_pos hl hk).le (mul_nonneg (sub_nonneg.2 H.k1) H.d_lt.le)]
  have h5 := mul_lt_mul_of_pos_right H.l_lt' hk
  have h6 : 1 + l < k * (1 - (k - m)) := lt_of_mul_lt_mul_left (by linarith) hm.le
  linarith [H.h_ge, mul_le_mul_of_nonneg_right H.h1 hS.le]

/-- `S K₀ ≥ (k + l) H₀`. -/
theorem red : Red (k + l) h k l m r f δ N M L x w := by
  have hv := sub_nonneg.2 H.k1
  refine { H.toSys with E_pos := H.d_lt, c_pos := by linarith [H.k1, H.hl], AZc := ?_ }
  have h1 : 0 ≤ m * x + (1 - k) * w := by
    linarith [mul_le_mul_of_nonneg_left H.wx (H.hl.trans H.lm).le, mul_pos H.d_lt H.hw]
  have h2 : (k + l) * (1 - δ + h * f) ≤ (1 + l) * (k * (1 - δ) + h * f) := by linarith [mul_nonneg hv (sub_pos.2 H.b).le]
  calc _ ≤ (1 + l) * (k * (1 - δ) + h * f) * (m * x + (1 - k) * w) := mul_le_mul_of_nonneg_right h2 h1
    _ = (1 + l) * ((k * (1 - δ) + h * f) * (m * x + (1 - k) * w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H.AZ (by linarith [H.hl])

theorem w_sq_le_M : w ^ 2 * ((k + l) * (1 - (k - m))) ≤ l * (k - m + l) * M :=
  H.red.w_sq_le.trans (mul_le_mul_of_nonneg_left H.U_le.2 (mul_pos H.hl H.D_pos).le)

/-- `2 l ≤ m`. -/
theorem two_l_le : 2 * l ≤ m := by
  by_contra! hc
  have hl := H.hl
  have hw := H.hw
  have hm := hl.trans H.lm
  have hx := hw.trans_le H.wx
  have hk : 0 < k := by linarith [H.k1]
  have hN : 0 < N := H.hM.trans_le H.MN
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = k * w - (m - l - l) * x := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := by rw [hξ]; linarith [mul_pos hk hw, mul_pos (sub_pos.2 hc) hx]
  have h1 : (2 * l) ^ 2 * N ≤ ξ ^ 2 := by
    have := H.AX
    rw [← hξ] at this
    linarith [sq_nonneg (ξ - 2 * f), mul_le_mul_of_nonneg_left H.F hl.le]
  have h2 : 2 * l * x ≤ ξ := by
    refine le_of_sq_le_sq ?_ hξ0.le
    linarith [mul_le_mul_of_nonneg_left H.xN.le (sq_nonneg (2 * l))]
  have h3 : m * ξ ≤ 2 * l * (k * w) := by
    linarith [mul_le_mul_of_nonneg_left (show m * x ≤ k * w by linarith) (sub_pos.2 hc).le, congrArg (m * ·) hξ]
  have h4 : m ^ 2 * N ≤ (k * w) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < (2 * l) ^ 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg m), pow_le_pow_left₀ (mul_pos hm hξ0).le h3 2]
  have hE := H.d_lt
  have h5 : m * ((k + l) * (1 - (k - m))) ≤ k * (l * (k - m + l)) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hm hN)
    linarith [mul_le_mul_of_nonneg_right h4 (mul_pos H.red.c_pos hE).le, mul_le_mul_of_nonneg_left H.red.w_sq_le (sq_nonneg k),
      mul_le_mul_of_nonneg_left H.U_le.1 (mul_pos (mul_pos hk hl) H.D_pos).le]
  have h6 : k + l < k * (k - m + l) := by
    refine lt_of_mul_lt_mul_left ?_ (mul_pos hm hE).le
    linarith [mul_lt_mul_of_pos_right H.l_lt' (mul_pos hk H.D_pos)]
  linarith [H.vl_lt, mul_nonneg (sub_nonneg.2 H.k1) hE.le]

/-- The row of `A`: `f (ξ - f) ≤ ξ² / 4`. -/
theorem AX_le : 4 * (l * (k * M - (m - l) * N)) ≤ ((k - m + 2 * l) * w) ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left H.wx (sub_nonneg.2 H.two_l_le)
  have h2 := mul_le_mul_of_nonneg_left (show k * w - (m - l - l) * x ≤ (k - m + 2 * l) * w by linarith) H.hf.le
  linarith [H.AX, sq_nonneg ((k - m + 2 * l) * w - 2 * f)]

/-- A row that is linear in `M`, `N` at `M / N = m / k`. -/
theorem at_F {p A : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A) (h : 4 * (k * M - (m - l) * N) * p ≤ A * (m * N + (1 - k) * M)) : 4 * l * k * p ≤ A * m := by
  refine le_of_mul_le_mul_right ?_ H.hM
  have hq := (sub_pos.2 H.lm).le
  have hm := (H.hl.trans H.lm).le
  linarith [mul_le_mul_of_nonneg_left h hm, mul_le_mul_of_nonneg_left H.F (mul_nonneg hq hp), mul_le_mul_of_nonneg_left H.F (mul_nonneg hA hm)]

/-- A row that is linear in `M`, `N` at a lower bound `y` of `M / N`. -/
theorem at_y {p A y : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A) (hy : y * N ≤ M) (h : 4 * (k * M - (m - l) * N) * p ≤ A * (m * N + (1 - k) * M)) :
    4 * (k * y - (m - l)) * p ≤ A * (m - (k - 1) * y) := by
  refine le_of_mul_le_mul_right ?_ (H.hM.trans_le H.MN)
  linarith [mul_le_mul_of_nonneg_left hy (mul_nonneg (zero_le_one.trans H.k1) hp), mul_le_mul_of_nonneg_left hy (mul_nonneg hA (sub_nonneg.2 H.k1))]

theorem coarse : l < 3 / 50 ∧ k - m < 53 / 100 := by
  have hl := H.hl
  have hE := H.d_lt
  have hd := sub_pos.2 H.m_lt
  have hv := sub_nonneg.2 H.k1
  have hp : 0 ≤ (k + l) * (1 - (k - m)) := (mul_pos H.red.c_pos hE).le
  have hA : 0 ≤ (k - m + 2 * l) ^ 2 * (k - m + l) := by positivity
  have hy : (k - m) * N ≤ M := (mul_le_mul_of_nonneg_right H.dr.le (H.hM.trans_le H.MN).le).trans H.rN
  have hr := H.red.weak_row H.AX_le
  have hw : ∀ a ∈ weak (k - m) (k - 1) l, a ≤ 0 := by
    simp only [weak, A, Ranges.m, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [H.at_F hp hA hr]
    · linarith [H.at_y hp hA hy hr]
    · linarith [H.v_le]
    · linarith [H.l_lt']
  have hl1 : l ≤ 1 := by linarith [H.two_l_le, H.v_lt]
  exact ⟨weak_l ⟨hd.le, by linarith⟩ ⟨hv, H.v_lt.le⟩ ⟨hl.le, hl1⟩ hw, weak_d ⟨hd.le, by linarith⟩ ⟨hv, H.v_lt.le⟩ ⟨hl.le, hl1⟩ hw⟩

/-- `N` isn't close to `M`. -/
theorem NM_lt : (1 - (k - m)) * (k - m + l) * (m * N + (1 - k) * M) < (1 + l) * (k + l) * m * (N - M) := by
  by_contra! hc
  obtain ⟨hl6, hd5⟩ := H.coarse
  have hl := H.hl
  have hE := H.d_lt
  have hd := sub_pos.2 H.m_lt
  have hk1 := H.k1
  have hm := hl.trans H.lm
  have hN : 0 < N := H.hM.trans_le H.MN
  have hD := H.D_pos
  have hED := mul_pos hE hD
  have hk : 0 < k := by linarith
  -- `k (N - M) (1 + l) ≤ (1 - d) D N`
  have h1 : k * ((1 + l) * (N - M)) ≤ (1 - (k - m)) * (k - m + l) * N := by
    refine le_of_mul_le_mul_left ?_ hm
    have a1 : (1 + l) * m * (N - M) * 1 ≤ (1 + l) * m * (N - M) * (k + l) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_pos (by linarith) hm).le (sub_nonneg.2 H.MN))
    have a2 : (1 + l) * m * (N - M) ≤ (1 - (k - m)) * (k - m + l) * (m * N + (1 - k) * M) := by linarith
    linarith [mul_le_mul_of_nonneg_left a2 hk.le, mul_le_mul_of_nonneg_left H.U_le.1 hED.le]
  have h2 : (k - m + l) ^ 2 * N ≤ (1 + l) * (k * M - (m - l) * N) := by linarith
  have h3 : 4 * ((k - m + l) ^ 2 * N) * (1 - (k - m)) ≤ (k - m + 2 * l) ^ 2 * (k - m + l) * N := by
    have a0 : 0 ≤ k * M - (m - l) * N := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (k - m + l) ^ 2 * N).trans h2) (by linarith)
    have a1 := mul_le_mul_of_nonneg_right h2 hE.le
    have a2 : (1 + l) * (k * M - (m - l) * N) * (1 - (k - m)) ≤ (k + l) * (k * M - (m - l) * N) * (1 - (k - m)) := by
      gcongr
    have a3 : m * N + (1 - k) * M ≤ N := H.U_le.2.trans H.MN
    have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ (k - m + 2 * l) ^ 2 * (k - m + l) by positivity)
    linarith only [a1, a2, a4, H.red.weak_row H.AX_le]
  have h4 : 4 * (k - m + l) * (1 - (k - m)) ≤ (k - m + 2 * l) ^ 2 :=
    le_of_mul_le_mul_right (by linarith) (mul_pos hD hN)
  nlinarith only [hl6, hd5, hl, hd, hED, h4]

theorem B0w_le : (1 - δ + f) * w ≤ (9 / 4 * l + r) * M := by
  obtain ⟨hl6, hd5⟩ := H.coarse
  have h1 : w ^ 2 ≤ 5 / 4 * l * M := by
    have a1 : 4 / 5 * (k - m + l) ≤ (k + l) * (1 - (k - m)) := by nlinarith only [hl6, hd5, H.k1, H.hl]
    refine le_of_mul_le_mul_left ?_ H.D_pos
    linarith [mul_le_mul_of_nonneg_right a1 (sq_nonneg w), H.w_sq_le_M]
  linarith [H.CP, mul_pos H.hδ H.hw, mul_pos H.hw (mul_pos H.hr (H.hw.trans_le H.wx))]

/-- **The ranges for `1 ≤ k`.** -/
theorem ranges : l < 9 / 400 ∧ l < 45 / 1000 * r ∧ k < 10255 / 10000 ∧ w < 1 / 28 := by
  obtain ⟨hl6, hd5⟩ := H.coarse
  have hl := H.hl
  have hE := H.d_lt
  have hd := sub_pos.2 H.m_lt
  have hv := sub_nonneg.2 H.k1
  have hr := H.hr
  have hD := H.D_pos
  have hw := H.red.w_le H.δ_lt H.NM_lt
  have hs := H.red.strong_row H.AX_le hw H.B0w_le
  have hp : 0 ≤ (1 + l) * ((k + l) * (1 - (k - m))) := (mul_pos (by linarith only [hl6, hl]) (mul_pos H.red.c_pos hE)).le
  have hA : 0 ≤ (k - m + 2 * l) ^ 2 * (k - m + l) * (9 / 4 * l + r) := by positivity
  obtain ⟨h1, h2⟩ := strong_l (d := k - m) (v := k - 1) (l := l) (r := r) ⟨hd.le, by linarith only [hl6, hd5, hl]⟩ ⟨hv, H.v_lt.le⟩ ⟨hl.le,
    by linarith only [hl6, hl]⟩ ⟨hr, H.r1.le⟩ (by
    simp only [strong, A, Ranges.m, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [H.at_F hp hA hs]
    · linarith only [H.at_y hp hA H.rN hs]
    · linarith only [H.v_le]
    · linarith only [H.dr]
    · linarith only [hl6]
    · linarith only [hd5])
  have hv2 : k < 10255 / 10000 := by
    have a1 := mul_le_mul_of_nonneg_left (show (47 / 100 : ℝ) ≤ (1 - (k - m)) * (1 + 2 * l) - 94 / 100 * l by nlinarith only [hd5, hl]) hv
    have a2 : l * (k - m + l) ≤ l * (5525 / 10000) := mul_le_mul_of_nonneg_left (by linarith only [hd5, h1]) hl.le
    have a3 := mul_nonneg hv hl.le
    nlinarith only [hl6, hl, h1, a1, a2, a3, H.v_le]
  refine ⟨h1, h2, hv2, ?_⟩
  have hf : f < 45 / 1000 := lt_of_mul_lt_mul_left (by linarith only [h2, H.rf]) hr.le
  have hB : 1 - δ + f ≤ 1045 / 1000 := by linarith only [hf, H.hδ]
  have hM := H.hM
  have b1 : (47 / 100) * w ≤ l * (k - m + l) * (1045 / 1000) := by
    refine le_of_mul_le_mul_right ?_ hM
    have c1 : 47 / 100 * (M * w) ≤ (1 + l) * ((k + l) * (1 - (k - m))) * (M * w) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_pos hM H.hw).le
      have : 1 * (1 * (47 / 100)) ≤ (1 + l) * ((k + l) * (1 - (k - m))) := by gcongr <;> linarith only [hl, hv, h1, hd5]
      linarith only [this]
    have c2 := mul_le_mul (mul_le_mul_of_nonneg_left H.U_le.2 (mul_pos hl hD).le) hB H.B0_pos.le (mul_pos (mul_pos hl hD) hM).le
    linarith only [hw, c1, c2]
  have b2 : l * (k - m + l) ≤ 9 / 400 * (5525 / 10000) := mul_le_mul h1.le (by linarith only [hd5, h1]) hD.le (by norm_num)
  linarith only [hl, h1, b1, b2]

end SysGe

end Minimality.H29.Ranges
