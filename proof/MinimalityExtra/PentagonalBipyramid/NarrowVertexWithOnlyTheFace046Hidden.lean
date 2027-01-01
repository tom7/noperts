module

public import MinimalityExtra.PentagonalBipyramid.NarrowVertexWithOneFaceHidden
public import MinimalityExtra.PentagonalBipyramid.PentagonShadowAndStoppedWall
public import MinimalityExtra.ViewAlongAnEdgeToTheOtherApex
public import MinimalityExtra.BipyramidWithAPlaneQuadrilateralOutline
public import MinimalityExtra.PentagonalBipyramid.Statements2
public import MinimalityExtra.PentagonalBipyramid.Statements4

@[expose] public section

/-!
# A narrow vertex with only the face `046` not seen

The face `045` is hidden in the view from `3` to `2` and `046` is not, and `c + k < 1`. `OneFaceHidden.classY_of_rest` leaves `K ≤ 0`, `N ≤ 0 ≤ v`, and
`a < m` or the tie `m = a`, `f = 1`. This is done here (`OneFaceHidden.restY`), by tests in views near a label or across a side.
-/

open scoped RealInnerProductSpace
open Finset Filter Topology

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.EdgeViewOfABipyramid (rename)
open MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces (vals235 vals346 det_ne valC)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

namespace OneFaceHidden

/-! ## Numbers -/

/-- The class of the face `045` seen and `046` not gives `k < J m`. -/
theorem k_lt {b m J c k H s0 : ℝ} (J0 : 0 < J) (c0 : 0 < c) (k0 : 0 < k) (H1 : H < 1) (s01 : s0 < 1)
    (e1 : J * H + c * s0 + k = 1) (X : (1 - b) * k + m * (1 - J - c) < 0) (Y : 0 ≤ 1 - c - k + J * (m - b)) : k < J * m := by
  have h0 : 0 < 1 - H := sub_pos.2 H1
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have hk : k = 1 - J * H - c * s0 := by linarith
  have W : 0 < J * (1 - H) + c * (1 - s0) := add_pos (mul_pos J0 h0) (mul_pos c0 p0)
  have h1 : k * (m - b + 1) < m * (J * (1 - H) + c * (1 - s0)) := by
    have e : m * (J * (1 - H) + c * (1 - s0)) - k * (m - b + 1) = -((1 - b) * k + m * (1 - J - c)) := by rw [hk]; ring
    linarith
  have h2 : J * (1 - H) + c * (1 - s0) ≤ J * (m - b + 1) := by
    have e : J * (m - b + 1) - (J * (1 - H) + c * (1 - s0)) = 1 - c - k + J * (m - b) := by rw [hk]; ring
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 k0.le
  refine lt_of_mul_lt_mul_right (a := J * (1 - H) + c * (1 - s0)) ?_ W.le
  have h4 := mul_lt_mul_of_pos_left h1 J0
  linarith

/-- The inequality behind `v < s1` in the other numbering. -/
theorem low_side {b m J c k H s0 : ℝ} (m0 : 0 < m) (J0 : 0 < J) (c0 : 0 < c) (k0 : 0 < k) (s01 : s0 < 1)
    (H0 : 0 < H) (Hs : H < s0) (bm : b < m + H) (kJ : k < J * m) (e1 : J * H + c * s0 + k = 1) :
    (s0 - H) * (b * k + m * c) < m * (1 - H) := by
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have d0 : 0 < s0 - H := sub_pos.2 Hs
  have hk : k = 1 - J * H - c * s0 := by linarith
  have h1 : (s0 - H) * (b * k + m * c) ≤ (s0 - H) * ((m + H) * k + m * c) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right bm.le k0.le]) d0.le
  have e : m * (1 - H) - (s0 - H) * ((m + H) * k + m * c) = m * (1 - s0) * (1 - c * (s0 - H)) + (s0 - H) * H * (m * J - k) := by
    rw [hk]; ring
  have h2 : c * (s0 - H) < 1 := by
    have h3 : c * s0 < 1 := by linarith [mul_pos J0 H0]
    linarith [mul_pos c0 H0]
  have h4 := mul_pos (mul_pos m0 p0) (sub_pos.2 h2)
  have h5 := mul_pos (mul_pos d0 H0) (show 0 < m * J - k by linarith)
  linarith

/-- The test on the short edge when `a < m` and `H < s0`. -/
theorem test_below {a b m J c k H s0 : ℝ} (b0 : 0 < b) (J0 : 0 < J) (c0 : 0 < c) (s01 : s0 < 1)
    (e1 : J * H + c * s0 + k = 1) (z0 : m < b * s0) (n1 : b - m < 1) (hp : 1 - H < b * (1 - s0))
    (A3 : c * (a - 1 - m) < b * (J + k - 1)) (nb : m < b) :
    (b * s0 - m) * (b * (1 - k) - c * (m - a)) ≤ H * (b - m) * (b * J + c) := by
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have hk : k = 1 - J * H - c * s0 := by linarith
  have z' : 0 < b * s0 - m := sub_pos.2 z0
  have h1 : c * (a - 1 + (b * s0 - m)) < b * J * (1 - H) := by
    have e : b * J * (1 - H) - c * (a - 1 + (b * s0 - m)) = b * (J + k - 1) - c * (a - 1 - m) := by rw [hk]; ring
    linarith
  have h2 : (b - m) * (1 - H) < b * (1 - s0) := by
    rcases le_or_gt (1 - H) 0 with q | q
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 nb).le q).trans_lt (mul_pos b0 p0)
    · exact (mul_le_of_le_one_left q.le n1.le).trans_lt hp
  have h3 : (b * s0 - m) * (1 - H) < b * (1 - s0) * H := by
    have e : (b * s0 - m) * (1 - H) = (b - m) * (1 - H) - b * (1 - s0) * (1 - H) := by ring
    linarith
  have h4 := mul_lt_mul_of_pos_left h1 z'
  have h5 := mul_lt_mul_of_pos_left h2 c0
  have h6 := mul_lt_mul_of_pos_left h3 (mul_pos b0 J0)
  have e : H * (b - m) * (b * J + c) - (b * s0 - m) * (b * (1 - k) - c * (m - a))
      = b * J * (b * (1 - s0) * H) - (b * s0 - m) * (c * (a - 1 + (b * s0 - m))) - c * ((b * s0 - m) - (b - m) * H) := by
    rw [hk]; ring
  have e' : c * ((b * s0 - m) - (b - m) * H) = c * ((b - m) * (1 - H)) - c * (b * (1 - s0)) := by ring
  linarith

/-- The test on the short edge when `m = a`. -/
theorem test_tie {b m J c k H s0 s1 : ℝ} (b0 : 0 < b) (m0 : 0 < m) (J0 : 0 < J) (c0 : 0 < c) (H0 : 0 < H) (s01 : s0 < 1)
    (e1 : J * H + c * s0 + k = 1) (z0 : m < b * s0) (nb : m < b) (R1 : 1 - J < c * s1 + k) (mb : b * s1 < m) (Hs : s0 < H) :
    (b * s0 - m) * (b * (1 - k)) ≤ H * (b - m) * (b * J + c) := by
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have hk : k = 1 - J * H - c * s0 := by linarith
  have z' : 0 < b * s0 - m := sub_pos.2 z0
  have s00 : 0 < s0 := pos_of_mul_pos_right (a := b) (m0.trans z0) b0.le
  have h1 : c * (s0 - s1) < J * (1 - H) := by linarith
  have h2 : c * (b * s0 - m) ≤ J * b * (1 - s0) := by
    have h3 : c * (b * s0 - m) ≤ c * (b * (s0 - s1)) := mul_le_mul_of_nonneg_left (by linarith) c0.le
    have h4 := mul_lt_mul_of_pos_left h1 b0
    have h5 := mul_le_mul_of_nonneg_left (show 1 - H ≤ 1 - s0 by linarith) (mul_pos b0 J0).le
    linarith
  have h6 := mul_le_mul_of_nonneg_right h2 (mul_pos b0 s00).le
  have h7 := mul_le_mul_of_nonneg_left Hs.le (mul_pos (mul_pos J0 b0) (mul_pos b0 p0)).le
  have h8 := mul_pos (mul_pos c0 (sub_pos.2 nb)) H0
  have e : H * (b - m) * (b * J + c) - (b * s0 - m) * (b * (1 - k))
      = J * b * (1 - s0) * (b * H) - c * (b * s0 - m) * (b * s0) + c * (b - m) * H := by
    rw [hk]; ring
  linarith

/-! The hypotheses of the lemmas on numbers can be met together. -/

example : (0.183 : ℝ) < 0.9 * 10 :=
  k_lt (b := 10.4) (m := 10) (J := 0.9) (c := 0.1) (k := 0.183) (H := 0.8) (s0 := 0.97)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ((0.97 : ℝ) - 0.8) * (10.4 * 0.183 + 10 * 0.1) < 10 * (1 - 0.8) :=
  low_side (b := 10.4) (m := 10) (J := 0.9) (c := 0.1) (k := 0.183) (H := 0.8) (s0 := 0.97)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

example : ((10.4 : ℝ) * 0.97 - 10) * (10.4 * (1 - 0.183) - 0.1 * (10 - 4)) ≤ 0.8 * (10.4 - 10) * (10.4 * 0.9 + 0.1) :=
  test_below (a := 4) (b := 10.4) (m := 10) (J := 0.9) (c := 0.1) (k := 0.183) (H := 0.8) (s0 := 0.97)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

example : ((1.5 : ℝ) * 0.85 - 1.2) * (1.5 * (1 - 0.295)) ≤ 0.9 * (1.5 - 1.2) * (1.5 * 0.5 + 0.3) :=
  test_tie (b := 1.5) (m := 1.2) (J := 0.5) (c := 0.3) (k := 0.295) (H := 0.9) (s0 := 0.85) (s1 := 0.75)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## The solids -/

/-- **The height test on the short edge**, general form (`Δ < 0` side of the other numbering). -/
theorem heightShort (R : N.Ring x U V) (L : N.Label) (H0 : 0 < N.H) (r : N.m < N.b * N.s0) (S0 : N.b * N.s0 < N.H + N.m)
    (ck : N.c + N.k < 1) (a1 : 1 < N.a) (am : N.a ≤ N.m) (e : N.i + N.f < 1 + N.d) (M : N.b * (1 - N.f) + N.d * (N.m - N.a) ≤ 0)
    (af : N.m ≤ N.a * N.f) (fim : N.f < N.i * N.m)
    (T : N.K * (N.b * (1 - N.k) - N.c * N.m) < (N.b * N.f - N.d * N.m) * (N.b * N.J - N.c * (N.a - 1)))
    (test0 : (N.b * N.s0 - N.m) * (N.b * (1 - N.k) - N.c * (N.m - N.a)) ≤ N.H * (N.b - N.m) * (N.b * N.J + N.c)) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have d0 := L.d0
  have c0 := L.c0
  have k0 := L.k0
  have J0 := L.J0
  have V0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  obtain ⟨hij, hJ1⟩ := other_bounds L H0 r S0
  have i0' : 0 < N.k + N.c * N.m / N.b := by positivity
  have c'0 : 0 < N.d * N.a / N.b := by positivity
  have d'0 : 0 < N.c * N.a / N.b := by positivity
  obtain ⟨s, hs'⟩ : ∃ s, N.a * N.H * s = N.H + N.m - N.b * N.s0 := ⟨_, mul_div_cancel₀ _ (mul_pos a0 H0).ne'⟩
  have s0 : 0 < s := by
    refine pos_of_mul_pos_right (a := N.a * N.H) ?_ (mul_pos a0 H0).le
    rw [hs']; linarith
  have X1 : N.b - N.b * N.k - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e1
  have Sm : N.H + N.m - N.b * N.s0 < N.m := by linarith [L.H1]
  have es' : s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b))) =
      (1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b) := by
    have X2 : N.b - N.b * N.f + N.d * N.m = N.b * N.i * N.H - N.d * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e2
    refine mul_left_cancel₀ (mul_pos (mul_pos b0 b0) H0).ne' ?_
    have e : N.b * N.b * N.H * (s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b)))) =
        N.a * N.H * s * (N.d * (N.b - N.b * N.k - N.c * N.m) + N.c * (N.b - N.b * N.f + N.d * N.m)) := by field_simp; ring
    have e' : N.b * N.b * N.H * ((1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b)) =
        N.H * ((N.b - N.b * N.f + N.d * N.m) * (N.J * N.b + N.c) - (N.b - N.b * N.k - N.c * N.m) * (N.i * N.b - N.d)) := by field_simp; ring
    rw [e, e', hs', X1, X2]; ring
  have bs' : N.a / N.m * s < 1 / N.m := by
    refine lt_of_mul_lt_mul_left (a := N.m * N.H) ?_ (mul_pos m0 H0).le
    have e : N.m * N.H * (N.a / N.m * s) = N.a * N.H * s := by field_simp
    have e' : N.m * N.H * (1 / N.m) = N.H := by field_simp
    rw [e, e', hs']; linarith
  have Jc' : 1 ≤ N.f - N.d * N.m / N.b + N.d * N.a / N.b := by
    have e : N.f - N.d * N.m / N.b + N.d * N.a / N.b = 1 + (N.d * (N.a - N.m) - N.b * (1 - N.f)) / N.b := by field_simp; ring
    rw [e]; exact le_add_of_nonneg_right (div_nonneg (by linarith) b0.le)
  have K' : N.c * N.a / N.b * (N.b / N.m - 1) < N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) := by
    refine sub_pos.1 ?_
    have e : N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.b / N.m - 1) = N.a * (1 - N.c - N.k) / N.m := by field_simp; ring
    rw [e]; exact div_pos (mul_pos a0 (by linarith)) m0
  have Jm' : (N.f - N.d * N.m / N.b) * (1 / N.m) < N.i - N.d / N.b := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (N.i - N.d / N.b) = N.m * (N.i * N.b - N.d) := by field_simp
    have e' : N.b * N.m * ((N.f - N.d * N.m / N.b) * (1 / N.m)) = N.f * N.b - N.d * N.m := by field_simp
    rw [e, e']
    linarith [mul_lt_mul_of_pos_left fim b0]
  have T' : (1 - (N.k + N.c * N.m / N.b)) * (1 - N.d * N.a / N.b - (N.i - N.d / N.b)) <
      (N.f - N.d * N.m / N.b) * (N.J + N.c / N.b - N.c * N.a / N.b) := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.b) ?_ (mul_pos b0 b0).le
    have e : N.b * N.b * ((1 - (N.k + N.c * N.m / N.b)) * (1 - N.d * N.a / N.b - (N.i - N.d / N.b)))
        = (N.b * (1 - N.k) - N.c * N.m) * (N.b * (1 - N.i) - N.d * (N.a - 1)) := by field_simp; ring
    have e' : N.b * N.b * ((N.f - N.d * N.m / N.b) * (N.J + N.c / N.b - N.c * N.a / N.b))
        = (N.b * N.f - N.d * N.m) * (N.b * N.J - N.c * (N.a - 1)) := by field_simp; ring
    rw [e, e']
    have T0 := T
    unfold Nums.K at T0
    linarith
  have R' : (1 - (N.k + N.c * N.m / N.b)) * (1 / N.H) = N.J + N.c / N.b - N.c * N.a / N.b * s := by
    refine mul_left_cancel₀ (mul_pos b0 H0).ne' ?_
    have e : N.b * N.H * ((1 - (N.k + N.c * N.m / N.b)) * (1 / N.H)) = N.b - N.b * N.k - N.c * N.m := by field_simp; ring
    have e' : N.b * N.H * (N.J + N.c / N.b - N.c * N.a / N.b * s) = N.H * (N.J * N.b + N.c) - N.c * (N.a * N.H * s) := by field_simp
    rw [e, e', hs', X1]; ring
  have last : N.a / N.m * (N.f - N.d * N.m / N.b + N.d * N.a / N.b + (N.k + N.c * N.m / N.b) * 0 + (N.i - N.d / N.b) - 1) <
      N.d * N.a / N.b * (N.b / N.m - 1 + N.a / N.m - 1 / N.m) := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (N.a / N.m * (N.f - N.d * N.m / N.b + N.d * N.a / N.b + (N.k + N.c * N.m / N.b) * 0 + (N.i - N.d / N.b) - 1))
        = N.a * (N.b * (N.f + N.i - 1) + N.d * (N.a - N.m - 1)) := by field_simp; ring
    have e' : N.b * N.m * (N.d * N.a / N.b * (N.b / N.m - 1 + N.a / N.m - 1 / N.m)) = N.a * (N.d * (N.b - N.m + N.a - 1)) := by
      field_simp
    rw [e, e']
    refine mul_lt_mul_of_pos_left ?_ a0
    have := mul_lt_mul_of_pos_left (show N.f + N.i - 1 < N.d by linarith) b0
    linarith
  rw [mul_zero, add_zero] at last
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  obtain ⟨v1, v2, v3⟩ := other_numbering (N := N) m0.ne' b0.ne' R.hm R.hA R.hB
  have F0 := EdgeViewOfABipyramid.rename R.b0 σ (t' := {0, 1, 5}) (by decide)
  have F1 := EdgeViewOfABipyramid.rename R.b4 σ (t' := {1, 2, 5}) (by decide)
  have F2 := EdgeViewOfABipyramid.rename R.b3 σ (t' := {2, 3, 5}) (by decide)
  have F3 := EdgeViewOfABipyramid.rename R.b2 σ (t' := {3, 4, 5}) (by decide)
  have F4 := EdgeViewOfABipyramid.rename R.b1 σ (t' := {0, 4, 5}) (by decide)
  have G0 := EdgeViewOfABipyramid.rename R.a0 σ (t' := {0, 1, 6}) (by decide)
  have G1 := EdgeViewOfABipyramid.rename R.a4 σ (t' := {1, 2, 6}) (by decide)
  have G2 := EdgeViewOfABipyramid.rename R.a3 σ (t' := {2, 3, 6}) (by decide)
  have G3 := EdgeViewOfABipyramid.rename R.a2 σ (t' := {3, 4, 6}) (by decide)
  have G4 := EdgeViewOfABipyramid.rename R.a1 σ (t' := {0, 4, 6}) (by decide)
  refine Loc.of_comp hσ ?_
  have test : (1 / N.m - N.a / N.m * s) * (1 - (N.k + N.c * N.m / N.b) + N.c * N.a / N.b) ≤ (N.b / N.m - 1) * (N.J + N.c / N.b) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos m0 H0) b0)
    have e : N.m * N.H * N.b * ((1 / N.m - N.a / N.m * s) * (1 - (N.k + N.c * N.m / N.b) + N.c * N.a / N.b))
        = (N.H - N.a * N.H * s) * (N.b - N.b * N.k - N.c * N.m + N.c * N.a) := by field_simp; ring
    have e' : N.m * N.H * N.b * ((N.b / N.m - 1) * (N.J + N.c / N.b)) = N.H * (N.b - N.m) * (N.b * N.J + N.c) := by
      field_simp
    have e'' : N.H - N.a * N.H * s = N.b * N.s0 - N.m := by rw [hs']; ring
    have e3 : N.b - N.b * N.k - N.c * N.m + N.c * N.a = N.b * (1 - N.k) - N.c * (N.m - N.a) := by ring
    rw [e, e', e'', e3]
    exact test0
  refine bipyramidHeightTestAtShortEdgeLocally (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1] ![U 0, U 4, U 3, U 2, U 1]
    (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b)
    (N.i - N.d / N.b) s (1 / N.H) F0 F1 F2 F3 F4 G0 G1 G2 G3 G4 v1 v2 v3 c'0 d'0 hij hJ1 es' R' s0 bs' ?_ Jm' Jc' ?_ K' last T' test
  · refine le_of_mul_le_mul_left ?_ (mul_pos m0 H0)
    have e : N.m * N.H * (N.a / N.m * s) = N.a * N.H * s := by field_simp
    have e' : N.m * N.H * (1 / N.H) = N.m := by field_simp
    rw [e, e', hs']; exact Sm.le
  · have e : N.a / N.m * (N.f - N.d * N.m / N.b) + N.d * N.a / N.b = N.a * N.f / N.m := by field_simp; ring
    rw [e, one_le_div m0]; exact af

/-- **A label and an edge to the other apex**: `a < m`, `a f ≤ m`, `H < s0`. -/
theorem labelEdge (R : N.Ring x U V) (L : N.Label) (H0 : 0 < N.H) (r : N.m < N.b * N.s0) (S0 : N.b * N.s0 < N.H + N.m)
    (ck : N.c + N.k < 1) (a1 : 1 < N.a) (am : N.a < N.m) (M : N.b * (1 - N.f) + N.d * (N.m - N.a) ≤ 0)
    (af : N.a * N.f ≤ N.m) (ia : 1 < N.i * N.a) (Hs : N.H < N.s0) (s00 : N.s0 < 1) (n1 : N.b - N.m < 1) (bH : N.b < N.m + N.H)
    (kJ : N.k < N.J * N.m) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have d0 := L.d0
  have c0 := L.c0
  have k0 := L.k0
  have J0 := L.J0
  have i0 := L.i0
  have s10 := L.s10
  have V0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  obtain ⟨hij, hJ1⟩ := other_bounds L H0 r S0
  obtain ⟨s, hs'⟩ : ∃ s, N.a * N.H * s = N.H + N.m - N.b * N.s0 := ⟨_, mul_div_cancel₀ _ (mul_pos a0 H0).ne'⟩
  have s0 : 0 < s := by
    refine pos_of_mul_pos_right (a := N.a * N.H) ?_ (mul_pos a0 H0).le
    rw [hs']; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, (1 - N.J) * Q = N.c * N.s1 + N.k := ⟨_, mul_div_cancel₀ _ (sub_pos.2 L.J1).ne'⟩
  have Q0 : 0 < Q := pos_of_mul_pos_right (a := 1 - N.J) (hQ ▸ add_pos (mul_pos c0 s10) k0) (sub_pos.2 L.J1).le
  have hQ' : (1 - N.i) * Q = N.f - N.d * N.s1 := by
    refine mul_left_cancel₀ (sub_pos.2 L.J1).ne' ?_
    linear_combination (1 - N.i) * hQ + L.es
  have X1 : N.b - N.b * N.k - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e1
  have es' : s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b))) =
      (1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b) := by
    have X2 : N.b - N.b * N.f + N.d * N.m = N.b * N.i * N.H - N.d * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e2
    refine mul_left_cancel₀ (mul_pos (mul_pos b0 b0) H0).ne' ?_
    have e : N.b * N.b * N.H * (s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b)))) =
        N.a * N.H * s * (N.d * (N.b - N.b * N.k - N.c * N.m) + N.c * (N.b - N.b * N.f + N.d * N.m)) := by field_simp; ring
    have e' : N.b * N.b * N.H * ((1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b)) =
        N.H * ((N.b - N.b * N.f + N.d * N.m) * (N.J * N.b + N.c) - (N.b - N.b * N.k - N.c * N.m) * (N.i * N.b - N.d)) := by field_simp; ring
    rw [e, e', hs', X1, X2]; ring
  have SH : N.H + N.m - N.b * N.s0 < N.H := by linarith
  have as1 : N.a * s < 1 := by
    refine lt_of_mul_lt_mul_left (a := N.H) ?_ H0.le
    linarith
  have e1' : (N.f - N.d * N.m / N.b) * (1 / Q) + N.d * N.a / N.b * ((Q + N.m - N.b * N.s1) / (N.a * Q)) + (N.i - N.d / N.b) = 1 := by
    have h : (N.f - N.d * N.m / N.b) * (1 / Q) + N.d * N.a / N.b * ((Q + N.m - N.b * N.s1) / (N.a * Q))
        = (N.f - N.d * N.s1 + N.d * Q / N.b) / Q := by field_simp; ring
    rw [h, ← hQ']; field_simp; ring
  have e2' : (N.k + N.c * N.m / N.b) * (1 / Q) - N.c * N.a / N.b * ((Q + N.m - N.b * N.s1) / (N.a * Q)) + (N.J + N.c / N.b) = 1 := by
    have h : (N.k + N.c * N.m / N.b) * (1 / Q) - N.c * N.a / N.b * ((Q + N.m - N.b * N.s1) / (N.a * Q))
        = (N.c * N.s1 + N.k - N.c * Q / N.b) / Q := by field_simp; ring
    rw [h, ← hQ]; field_simp; ring
  have s01' : s < (Q + N.m - N.b * N.s1) / (N.a * Q) := by
    rw [lt_div_iff₀ (mul_pos a0 Q0)]
    refine lt_of_mul_lt_mul_left (a := N.H) ?_ H0.le
    have e : N.H * (s * (N.a * Q)) = Q * (N.a * N.H * s) := by ring
    rw [e, hs']
    have h1 := mul_neg_of_pos_of_neg Q0 (show N.m - N.b * N.s0 < 0 by linarith)
    have h2 := mul_pos H0 (sub_pos.2 L.mb)
    linarith
  have s11' : s < 1 := lt_of_le_of_lt (le_mul_of_one_le_left s0.le a1.le) as1
  have R1' : 1 - (N.f - N.d * N.m / N.b) < N.d * N.a / N.b * s + (N.i - N.d / N.b) := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.H) ?_ (mul_pos b0 H0).le
    have e : N.b * N.H * (N.d * N.a / N.b * s + (N.i - N.d / N.b)) = N.d * (N.a * N.H * s) + N.H * (N.i * N.b - N.d) := by field_simp
    have e' : N.b * N.H * (1 - (N.f - N.d * N.m / N.b)) = N.H * (N.b * (1 - N.f) + N.d * N.m) := by field_simp; ring
    rw [e, e', hs']
    have h : 0 < N.b * (1 - N.f) + N.d * N.m := by
      have h' : 0 < N.b * (1 - (N.f - N.d * N.m / N.b)) := mul_pos b0 (sub_pos.2 hJ1)
      have q : N.b * (1 - (N.f - N.d * N.m / N.b)) = N.b * (1 - N.f) + N.d * N.m := by field_simp; ring
      linarith
    have q := mul_pos (sub_pos.2 L.H1) h
    have f2 : N.b * (1 - N.f) = N.b * (N.i * N.H - N.d * N.s0) := by
      have : 1 - N.f = N.i * N.H - N.d * N.s0 := by linarith [L.e2]
      rw [this]
    have id : N.d * (N.H + N.m - N.b * N.s0) + N.H * (N.i * N.b - N.d) - N.H * (N.b * (1 - N.f) + N.d * N.m)
        = (1 - N.H) * (N.b * (N.i * N.H - N.d * N.s0) + N.d * N.m) := by
      rw [f2]; ring
    rw [f2] at q ⊢
    linarith
  have mb'' : N.a / N.m * s < 1 / N.m := by
    have e : N.a / N.m * s = N.a * s / N.m := by ring
    rw [e]; exact div_lt_div_of_pos_right as1 m0
  have v1' : 1 - (N.J + N.c / N.b) - (N.k + N.c * N.m / N.b) * (N.b / N.m - 1 / N.m) <
      ((N.k + N.c * N.m / N.b) * (N.a / N.m) - N.c * N.a / N.b) * s := by
    have low := low_side m0 J0 c0 k0 s00 H0 Hs bH kJ L.e1
    refine lt_of_mul_lt_mul_left (a := N.m * N.H * N.b) ?_ (mul_pos (mul_pos m0 H0) b0).le
    have e : N.m * N.H * N.b * (((N.k + N.c * N.m / N.b) * (N.a / N.m) - N.c * N.a / N.b) * s) = N.k * N.b * (N.a * N.H * s) := by
      field_simp; ring
    have e' : N.m * N.H * N.b * (1 - (N.J + N.c / N.b) - (N.k + N.c * N.m / N.b) * (N.b / N.m - 1 / N.m))
        = N.H * (N.m * N.b - N.J * N.m * N.b - N.c * N.m - (N.k * N.b + N.c * N.m) * (N.b - 1)) := by field_simp; ring
    rw [e, e', hs']
    have id : N.k * N.b * (N.H + N.m - N.b * N.s0) - N.H * (N.m * N.b - N.J * N.m * N.b - N.c * N.m - (N.k * N.b + N.c * N.m) * (N.b - 1))
        = N.b * (N.m * (1 - N.H) - (N.s0 - N.H) * (N.b * N.k + N.m * N.c)) := by
      have hk : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith [L.e1]
      rw [hk]; ring
    have := mul_pos b0 (sub_pos.2 low)
    linarith
  have di' : N.c * N.a / N.b < (N.k + N.c * N.m / N.b) * (N.a / N.m) := by
    have e : (N.k + N.c * N.m / N.b) * (N.a / N.m) = N.c * N.a / N.b + N.k * N.a / N.m := by field_simp; ring
    rw [e]; exact lt_add_of_pos_right _ (div_pos (mul_pos k0 a0) m0)
  have M1' : N.a / N.m * (N.f - N.d * N.m / N.b) + N.d * N.a / N.b ≤ 1 := by
    have e : N.a / N.m * (N.f - N.d * N.m / N.b) + N.d * N.a / N.b = N.a * N.f / N.m := by field_simp; ring
    rw [e, div_le_one m0]; exact af
  have F0' : 1 - (N.f - N.d * N.m / N.b) - N.d * N.a / N.b ≤ 0 := by
    have e : 1 - (N.f - N.d * N.m / N.b) - N.d * N.a / N.b = (N.b * (1 - N.f) + N.d * (N.m - N.a)) / N.b := by field_simp; ring
    rw [e]; exact div_nonpos_of_nonpos_of_nonneg M b0.le
  have G0' : 0 < N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.b / N.m - 1) := by
    have e : N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.b / N.m - 1) = N.a * (1 - N.c - N.k) / N.m := by field_simp; ring
    rw [e]; exact div_pos (mul_pos a0 (by linarith)) m0
  have b1' : N.a / N.m ≤ 1 := (div_le_one m0).2 am.le
  have mb3 : 1 / N.m < N.a / N.m := div_lt_div_of_pos_right a1 m0
  have am' : N.b / N.m - 1 < 1 / N.m := by
    have e : N.b / N.m - 1 = (N.b - N.m) / N.m := by field_simp
    rw [e]; exact div_lt_div_of_pos_right n1 m0
  have u0Q' : (1 - (N.f - N.d * N.m / N.b)) * (N.b / N.m - 1 / N.m + N.a / N.m * s) < (N.i - N.d / N.b) + N.d * N.a / N.b * s := by
    have R' : (1 - (N.f - N.d * N.m / N.b)) * (1 / N.H) = (N.i - N.d / N.b) + N.d * N.a / N.b * s := by
      have X2 : N.b - N.b * N.f + N.d * N.m = N.b * N.i * N.H - N.d * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e2
      refine mul_left_cancel₀ (mul_pos b0 H0).ne' ?_
      have e : N.b * N.H * ((1 - (N.f - N.d * N.m / N.b)) * (1 / N.H)) = N.b - N.b * N.f + N.d * N.m := by field_simp; ring
      have e' : N.b * N.H * ((N.i - N.d / N.b) + N.d * N.a / N.b * s) = N.H * (N.i * N.b - N.d) + N.d * (N.a * N.H * s) := by field_simp
      rw [e, e', hs', X2]; ring
    rw [← R']
    refine mul_lt_mul_of_pos_left ?_ (sub_pos.2 hJ1)
    refine lt_of_mul_lt_mul_left (a := N.m * N.H) ?_ (mul_pos m0 H0).le
    have e : N.m * N.H * (N.b / N.m - 1 / N.m + N.a / N.m * s) = N.H * (N.b - 1) + N.a * N.H * s := by field_simp
    have e' : N.m * N.H * (1 / N.H) = N.m := by field_simp
    rw [e, e', hs']
    have := mul_lt_mul_of_pos_left Hs b0
    linarith
  have Jm' : (N.f - N.d * N.m / N.b) * (1 / N.m) < N.i - N.d / N.b := by
    refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (N.i - N.d / N.b) = N.m * (N.i * N.b - N.d) := by field_simp
    have e' : N.b * N.m * ((N.f - N.d * N.m / N.b) * (1 / N.m)) = N.f * N.b - N.d * N.m := by field_simp
    rw [e, e']
    have fim : N.f < N.i * N.m := by
      refine lt_of_mul_lt_mul_left (a := N.a) ?_ a0.le
      have := mul_lt_mul_of_pos_right ia m0
      linarith
    linarith [mul_lt_mul_of_pos_left fim b0]
  have side : 1 - N.d * N.a / N.b - (N.i - N.d / N.b) ≤ (N.f - N.d * N.m / N.b) * (N.a / N.m - 1 / N.m) ∨
      ((N.f - N.d * N.m / N.b) * (N.a / N.m - 1 / N.m) < 1 - N.d * N.a / N.b - (N.i - N.d / N.b) ∧
        N.a / N.m * (N.f - N.d * N.m / N.b) + N.d * N.a / N.b < 1 ∧
        1 / N.m * (1 - N.d * N.a / N.b) < N.a / N.m * (N.i - N.d / N.b)) := by
    rcases le_or_gt (1 - N.d * N.a / N.b - (N.i - N.d / N.b)) ((N.f - N.d * N.m / N.b) * (N.a / N.m - 1 / N.m)) with h | h
    · exact .inl h
    refine .inr ⟨h, ?_, ?_⟩
    · refine lt_of_le_of_ne M1' fun q => ?_
      have e : (N.f - N.d * N.m / N.b) * (N.a / N.m - 1 / N.m)
          = N.a / N.m * (N.f - N.d * N.m / N.b) - (N.f - N.d * N.m / N.b) * (1 / N.m) := by ring
      linarith
    · refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
      have e : N.b * N.m * (1 / N.m * (1 - N.d * N.a / N.b)) = N.b - N.d * N.a := by field_simp
      have e' : N.b * N.m * (N.a / N.m * (N.i - N.d / N.b)) = N.a * (N.i * N.b - N.d) := by field_simp
      rw [e, e']
      linarith [mul_lt_mul_of_pos_left ia b0]
  intro A
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  have h : Loc fun i => A (x (σ i)) := by
    have RA := StoppedWall.Ring.map R A
    obtain ⟨v1, v2, v3⟩ := other_numbering (N := N) m0.ne' b0.ne' RA.hm RA.hA RA.hB
    have W : StoppedWall.Ring (fun i => A (x (σ i)))
        (fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (![V 0, V 4, V 3, V 2, V 1] j))
        (fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (![U 0, U 4, U 3, U 2, U 1] j))
        (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) (N.f - N.d * N.m / N.b)
        (N.d * N.a / N.b) (N.i - N.d / N.b) :=
      { a0 := EdgeViewOfABipyramid.rename RA.b0 σ (by decide), a1 := EdgeViewOfABipyramid.rename RA.b4 σ (by decide),
        a2 := EdgeViewOfABipyramid.rename RA.b3 σ (by decide), a3 := EdgeViewOfABipyramid.rename RA.b2 σ (by decide),
        a4 := EdgeViewOfABipyramid.rename RA.b1 σ (by decide), b0 := EdgeViewOfABipyramid.rename RA.a0 σ (by decide),
        b1 := EdgeViewOfABipyramid.rename RA.a4 σ (by decide), b2 := EdgeViewOfABipyramid.rename RA.a3 σ (by decide),
        b3 := EdgeViewOfABipyramid.rename RA.a2 σ (by decide), b4 := EdgeViewOfABipyramid.rename RA.a1 σ (by decide),
        hm := v1, hA := v2, hB := v3, c0 := div_pos (mul_pos d0 a0) b0, d0 := div_pos (mul_pos c0 a0) b0, iJ := hij, J1 := hJ1 }
    intro B
    have S : EdgeToTheOtherApex.Shape (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b)
        (N.f - N.d * N.m / N.b) (N.d * N.a / N.b) (N.i - N.d / N.b) (1 / Q) ((Q + N.m - N.b * N.s1) / (N.a * Q)) s :=
      { a0 := div_pos b0 m0, b0 := div_pos a0 m0, m0 := div_pos one_pos m0,
        i0 := add_pos k0 (div_pos (mul_pos c0 m0) b0), d0 := div_pos (mul_pos c0 a0) b0, c0 := div_pos (mul_pos d0 a0) b0,
        k0 := by
          have e : N.i - N.d / N.b = (N.i * N.b - N.d) / N.b := by field_simp
          rw [e]; exact div_pos (sub_pos.2 L.di) b0
        iJ := hij, J1 := hJ1, e1 := e1', e2 := e2', es := es', s10 := s0, s01 := s01', s11 := s11', R1 := R1', mb := mb'', v1 := v1',
        di := di', M1 := M1', F0 := F0', G0 := G0', b1 := b1', mb' := mb3, am := am', u0Q := u0Q', K0 := Jm', side := side }
    exact EdgeToTheOtherApex.isLocallyRupert_of_shape (StoppedWall.Ring.map W B) S
  have h' := h (LinearEquiv.refl ℝ ℝ³)
  have e : (univ.image fun i => (LinearEquiv.refl ℝ ℝ³) (A (x (σ i)))) = univ.image fun i => A (x i) := by
    have q := Finset.image_univ_of_surjective (Finite.surjective_of_injective hσ)
    conv_rhs => rw [← q, Finset.image_image]
    rfl
  rw [e] at h'
  exact h'

/-- **The side `12` across the plane of `4`, `5`, `6`**. -/
theorem sideFour (R : N.Ring x U V) (L : N.Label) (ck : N.c + N.k < 1) (ab : 1 + N.m < N.a + N.b) (e : 1 + N.d ≤ N.i + N.f)
    (af : N.m < N.a * N.f) (ia : 1 < N.i * N.a)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < N.a * ((N.i - N.d) * N.k + N.f * (1 - N.J - N.c))) (nb : N.m < N.b) : Loc x := by
  have a0 := L.a0
  have J0 := L.J0
  have k0 := L.k0
  obtain ⟨p045, e045, g045⟩ := vals045 R
  obtain ⟨g046, e046, p046⟩ := vals046 R
  obtain ⟨p3, e3, g3⟩ := TwoSeenApexFaces.vals345 R L
  obtain ⟨p4, e4, g4⟩ := vals346 R L
  have B : ∀ n : ℝ³, ⟪n, x 1 - x 3⟫ = N.i * ⟪n, x 5 - x 3⟫ - N.d * ⟪n, x 4 - x 3⟫ + N.f * ⟪n, x 6 - x 3⟫ := fun n => by
    rw [R.hB]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  have diff : ∀ n : ℝ³, N.a * ⟪n, x 1 - x 2⟫ = N.a * (N.i * ⟪n, x 5 - x 3⟫ - N.d * ⟪n, x 4 - x 3⟫ + N.f * ⟪n, x 6 - x 3⟫)
      - (⟪n, x 5 - x 3⟫ - N.b * ⟪n, x 4 - x 3⟫ + N.m * ⟪n, x 6 - x 3⟫) := fun n => by
    rw [← sub_sub_sub_cancel_right (x 1) (x 2) (x 3), inner_sub_right, B, valC R L]
    field_simp
  intro A
  refine bipyramidWithSideAcrossPlaneLocally (fun i => x (![4, 0, 1, 2, 3, 5, 6] i)) ![U 4, U 0, U 1, U 2, U 3]
    ![V 4, V 0, V 1, V 2, V 3] (rename R.a4 _ (by decide)) (rename R.a0 _ (by decide)) (rename R.a1 _ (by decide))
    (rename R.a2 _ (by decide)) (rename R.a3 _ (by decide)) (rename R.b4 _ (by decide)) (rename R.b0 _ (by decide))
    (rename R.b1 _ (by decide)) (rename R.b2 _ (by decide)) (rename R.b3 _ (by decide)) ?_ ?_ ?_ ?_ ?_ A |> fun h => ?_
  rotate_left
  · change 0 < ⟪U 4, x 1 - x 2⟫
    refine pos_of_mul_pos_right (a := N.a * N.k) ?_ (mul_pos a0 k0).le
    have t : N.a * N.k * ⟪U 4, x 1 - x 2⟫ = ⟪U 4, x 5 - x 3⟫ *
        (N.a * ((N.i - N.d) * N.k + N.f * (1 - N.J - N.c)) - ((1 - N.b) * N.k + N.m * (1 - N.J - N.c))) := by
      have h := diff (U 4)
      rw [e045] at h
      linear_combination N.k * h + (N.a * N.f - N.m) * g045
    rw [t]; exact mul_pos p045 (sub_pos.2 X)
  · change 0 < ⟪V 4, x 1 - x 2⟫
    refine pos_of_mul_pos_right (a := N.a * N.J) ?_ (mul_pos a0 J0).le
    have t : N.a * N.J * ⟪V 4, x 1 - x 2⟫ = ⟪V 4, x 6 - x 3⟫ *
        ((1 - N.c - N.k) * (N.a * N.i - 1) + N.J * (N.a * (N.f - N.d) + N.b - N.m)) := by
      have h := diff (V 4)
      rw [e046] at h
      linear_combination N.J * h + (N.a * N.i - 1) * p046
    rw [t]
    refine mul_pos g046 (add_pos (mul_pos (by linarith) (by linarith)) (mul_pos J0 ?_))
    have h1 : 0 < N.f - N.d := by linarith [L.iJ.trans L.J1]
    linarith [mul_pos a0 h1, L.b0, show 0 < N.b - N.m by linarith]
  · change ⟪U 3, x 1 - x 2⟫ < 0
    refine neg_of_mul_neg_right (a := N.a) ?_ a0.le
    have h := diff (U 3)
    rw [p3, e3] at h
    have := mul_neg_of_pos_of_neg (sub_pos.2 af) g3
    linarith
  · change ⟪V 3, x 1 - x 2⟫ < 0
    refine neg_of_mul_neg_right (a := N.a) ?_ a0.le
    have h := diff (V 3)
    rw [e4, g4] at h
    have := mul_neg_of_pos_of_neg (sub_pos.2 ia) p4
    linarith
  · change det3 (x 5 - x 4) (x 6 - x 4) (x 1 - x 4) * det3 (x 5 - x 4) (x 6 - x 4) (x 2 - x 4) ≤ 0
    have key : ∀ {C B p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → B = N.i • p - N.d • e + N.f • g →
        N.a * (det3 (p - e) (g - e) (B - e) * det3 (p - e) (g - e) (C - e))
          = -((N.i + N.f - 1 - N.d) * (N.a + N.b - 1 - N.m) * (det3 p e g * det3 p e g)) := fun {C B p e g} h hB => by
      have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by
        have := L.a0.ne'
        rw [h]; match_scalars <;> field_simp <;> ring
      have := L.a0.ne'
      clear h; subst hC hB
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    have h := key R.hm R.hB
    simp only [sub_sub_sub_cancel_right] at h
    refine nonpos_of_mul_nonpos_right (a := N.a) ?_ a0
    rw [h]
    exact neg_nonpos_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_self_nonneg _))
  · have q : (univ.image fun i => A (x (![4, 0, 1, 2, 3, 5, 6] i))) = univ.image fun i => A (x i) := by
      have hσ : Function.Injective (![4, 0, 1, 2, 3, 5, 6] : Fin 7 → Fin 7) := by decide
      conv_rhs => rw [← Finset.image_univ_of_surjective (Finite.surjective_of_injective hσ), Finset.image_image]
      rfl
    rw [q] at h
    exact h

/-- **The pentagon shadow** at `m = a`, `f = 1`, `i = d`. -/
theorem shadowTie (R : N.Ring x U V) (L : N.Label) (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1)) (a1 : 1 < N.a)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (kJ : N.k < N.J * N.m)
    (ma : N.m = N.a) (f1 : N.f = 1) (id : N.i = N.d) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have J0 := L.J0
  have c0 := L.c0
  have k0 := L.k0
  have i1 : N.i < 1 := L.iJ.trans L.J1
  obtain ⟨g015, e015, p015⟩ := vals015 R L
  obtain ⟨g016, e016, p016⟩ := vals016 R L
  obtain ⟨p125, C125, e125, f125⟩ := vals125 R
  obtain ⟨g126, C126, e126, f126⟩ := vals126 R
  obtain ⟨p045, e045, g045⟩ := vals045 R
  obtain ⟨g046, e046, p046⟩ := vals046 R
  obtain ⟨p3, e3, g3⟩ := TwoSeenApexFaces.vals345 R L
  obtain ⟨Q, hQ⟩ : ∃ r : ℝ, ⟪U 0, x 5 - x 3⟫ = r * ⟪U 0, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ g015.ne').symm⟩
  have Q0 : 0 < Q := pos_of_mul_pos_left (hQ ▸ p015) g015.le
  have s10 := L.s10
  have s00 : 0 < N.s0 := L.s10.trans L.s01
  obtain ⟨h, h0, h1, hQ1, hH⟩ : ∃ h : ℝ, 0 < h ∧ h < 1 ∧ 0 < N.b * N.s1 + h * -Q ∧ 0 < N.b * N.s0 + h * -N.H := by
    have ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ 0 < 1 + h * -1 ∧ 0 < N.b * N.s1 + h * -Q ∧ 0 < N.b * N.s0 + h * -N.H :=
      (eventually_mem_nhdsWithin.mono fun _ h => h).and ((pos_near_line one_pos _).and
        ((pos_near_line (mul_pos b0 s10) _).and (pos_near_line (mul_pos b0 s00) _)))
    obtain ⟨h, h0, h1, h2, h3⟩ := ev.exists
    exact ⟨h, h0, by linarith, h2, h3⟩
  have T0 : ⟪U 1, x 6 - x 3⟫ ≤ 0 := by
    have W0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
    have K0 : N.K ≤ 0 := by unfold Nums.K; linarith
    have q : (N.b * N.f - N.d * N.m) * ⟪U 1, x 6 - x 3⟫ ≤ 0 := f125 ▸ mul_nonpos_of_nonpos_of_nonneg K0 p125.le
    exact nonpos_of_mul_nonpos_right q W0
  have M0 : N.b * (1 - N.f) + N.d * (N.m - N.a) = 0 := by rw [f1, ma]; ring
  have V1p : ⟪V 1, x 5 - x 3⟫ = 0 := by
    rw [M0, zero_mul] at f126
    exact (mul_eq_zero.1 f126).resolve_left (sub_pos.2 L.di).ne'
  have V1e : ⟪V 1, x 4 - x 3⟫ = 0 := by
    rw [V1p, ← ma, sub_self, zero_mul, sub_zero] at e126
    exact (mul_eq_zero.1 e126).resolve_left b0.ne'
  intro A
  refine bipyPentagonShadowAlongApexEdgeLocally x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k h
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB c0 L.d0 L.iJ.le L.J1 kJ.le ?_ ?_ (.inr ?_) h0 h1.le ?_ A
  · have t : (N.k * N.a) * ⟪U 4, x 2 - x 3⟫ = ⟪U 4, x 5 - x 3⟫ * ((1 - N.b) * N.k + N.m * (1 - N.J - N.c)) := by
      have e := R.ev (U 4)
      have h1 := e.1
      rw [e045] at h1
      linear_combination -N.k * h1 + N.m * g045
    exact neg_of_mul_neg_right (t ▸ mul_neg_of_pos_of_neg p045 X) (mul_pos k0 a0).le
  · have t : N.J * ⟪V 4, x 1 - x 5⟫ = ⟪V 4, x 6 - x 3⟫ * ((1 - N.i) * (N.J + N.c + N.k - 1)) := by
      rw [← sub_sub_sub_cancel_right (x 1) (x 5) (x 3), inner_sub_right]
      have h1 := (R.ev (V 4)).2.2
      rw [e046, f1, ← id] at h1
      linear_combination N.J * h1 - (1 - N.i) * p046
    exact pos_of_mul_pos_right (t ▸ mul_pos g046 (mul_pos (sub_pos.2 i1) (by linarith [L.big]))) J0.le
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, e015]
    linarith [mul_pos (sub_pos.2 L.mb) g015]
  · have lim : Tendsto (fun t : ℝ => N.b • (x 4 - x 3) - h • (x 5 - x 3) + t • -(x 6 - x 3)) (𝓝[>] 0)
        (𝓝 (N.b • (x 4 - x 3) - h • (x 5 - x 3))) := by
      have c : Continuous fun t : ℝ => N.b • (x 4 - x 3) - h • (x 5 - x 3) + t • -(x 6 - x 3) := by fun_prop
      have t0 := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using t0
    refine mem_closure_of_tendsto lim ?_
    have val : ∀ (n : ℝ³) (t : ℝ), ⟪n, N.b • (x 4 - x 3) - h • (x 5 - x 3) + t • -(x 6 - x 3)⟫
        = N.b * ⟪n, x 4 - x 3⟫ - h * ⟪n, x 5 - x 3⟫ + t * -⟪n, x 6 - x 3⟫ := fun n t => by
      simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_neg_right]
    have U0 : 0 < ⟪U 0, x 4 - x 3⟫ * N.b - h * ⟪U 0, x 5 - x 3⟫ := by
      have e : ⟪U 0, x 4 - x 3⟫ * N.b - h * ⟪U 0, x 5 - x 3⟫ = (N.b * N.s1 + h * -Q) * ⟪U 0, x 6 - x 3⟫ := by
        rw [e015, hQ]; ring
      rw [e]; exact mul_pos hQ1 g015
    have U1 : N.b * ⟪U 1, x 4 - x 3⟫ - h * ⟪U 1, x 5 - x 3⟫ < 0 := by
      have h1' := mul_nonpos_of_nonneg_of_nonpos L.m0.le T0
      have h2 := mul_pos (show 0 < N.a - 1 + h by linarith) p125
      linear_combination h1' + h2 + e125
    have W0 : 0 < N.b * ⟪V 0, x 4 - x 3⟫ - h * ⟪V 0, x 5 - x 3⟫ := by
      have e : N.b * ⟪V 0, x 4 - x 3⟫ - h * ⟪V 0, x 5 - x 3⟫ = (N.b * N.s0 + h * -N.H) * ⟪V 0, x 6 - x 3⟫ := by
        rw [e016, p016]; ring
      rw [e]; exact mul_pos hH g016
    have W2 : N.b * ⟪V 2, x 4 - x 3⟫ - h * ⟪V 2, x 5 - x 3⟫ < 0 := by
      have p2 : ⟪V 2, x 6 - x 3⟫ = 0 := by simpa using face_eq R.b2 6 3
      have C2 : ⟪V 2, x 2 - x 3⟫ = 0 := by simpa using face_eq R.b2 2 3
      have e2 : ⟪V 2, x 4 - x 3⟫ < 0 := by simpa using face_lt R.b2 4 3
      have P2 : ⟪V 2, x 5 - x 3⟫ = N.b * ⟪V 2, x 4 - x 3⟫ := by
        have h := (R.ev (V 2)).1
        rw [p2, C2] at h; linear_combination h
      rw [P2]
      have := mul_neg_of_pos_of_neg (mul_pos b0 (sub_pos.2 h1)) e2
      linarith
    have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < (⟪U 0, x 4 - x 3⟫ * N.b - h * ⟪U 0, x 5 - x 3⟫) + t * -⟪U 0, x 6 - x 3⟫ ∧
        0 < -(N.b * ⟪U 1, x 4 - x 3⟫ - h * ⟪U 1, x 5 - x 3⟫) + t * ⟪U 1, x 6 - x 3⟫ ∧
        0 < (N.b * ⟪V 0, x 4 - x 3⟫ - h * ⟪V 0, x 5 - x 3⟫) + t * -⟪V 0, x 6 - x 3⟫ ∧
        0 < -(N.b * ⟪V 2, x 4 - x 3⟫ - h * ⟪V 2, x 5 - x 3⟫) + t * ⟪V 2, x 6 - x 3⟫ :=
      (eventually_mem_nhdsWithin.mono fun _ h => h).and ((pos_near_line U0 _).and ((pos_near_line (neg_pos.2 U1) _).and
        ((pos_near_line W0 _).and (pos_near_line (neg_pos.2 W2) _))))
    refine ev.mono fun t ⟨t0, q0, q1, q2, q3⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [val]; linarith
    · rw [val]; linarith
    · rw [val, e3, p3, mul_zero, mul_zero, sub_zero, zero_add]; exact mul_pos t0 (neg_pos.2 g3)
    · rw [val]; linarith
    · rw [val, V1e, V1p, mul_zero, mul_zero, sub_zero, zero_add]; exact mul_neg_of_pos_of_neg t0 (neg_neg_of_pos g126)
    · rw [val]; linarith

/-- **A view behind the vertex `3`** at `H ≥ s0`. -/
theorem behindAbove (R : N.Ring x U V) (L : N.Label) (H0 : 0 < N.H) (r : N.m < N.b * N.s0) (mb : N.m < N.b) (ck : N.c + N.k < 1)
    (a1 : 1 < N.a) (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1)) (e : N.i + N.f < 1 + N.d)
    (ab : 1 + N.m < N.a + N.b) (Hs : N.s0 ≤ N.H) (s01 : N.s0 < 1)
    (X4 : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (W2 : N.c * N.m * (N.H + N.b * (1 - N.s0)) < N.b * (1 - N.k) * (N.H + N.m - N.b * N.s0)) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have c0 := L.c0
  have k0 := L.k0
  have J0 := L.J0
  have s00 : 0 < N.s0 := L.s10.trans L.s01
  have D0 : 0 < N.b * (1 - N.k) - N.c * N.m := by
    have e : N.b * (1 - N.k) - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e1
    rw [e]; exact add_pos (mul_pos (mul_pos b0 J0) H0) (mul_pos c0 (sub_pos.2 r))
  have ck' : 0 < 1 - N.c - N.k := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, (N.b * (1 - N.k) - N.c * N.m) * Z = N.m * (1 - N.c - N.k) := ⟨_, mul_div_cancel₀ _ D0.ne'⟩
  have Z0 : 0 < Z := pos_of_mul_pos_right (hZ ▸ mul_pos m0 ck') D0.le
  have Zr : N.b * Z ≤ N.m := by
    refine le_of_mul_le_mul_left ?_ D0
    have h := mul_le_mul_of_nonneg_left mb.le (mul_pos m0 c0).le
    linear_combination h + N.b * hZ
  have XbZ : N.b * (N.s0 - Z) ≤ N.H := by
    refine le_of_mul_le_mul_left ?_ D0
    have h := W2.le
    linear_combination h - N.b * hZ
  obtain ⟨X, hX⟩ : ∃ X, N.H * X = N.s0 - Z := ⟨_, mul_div_cancel₀ _ H0.ne'⟩
  have X1 : X ≤ 1 := le_of_mul_le_mul_left (by linarith) H0
  have Xb : N.b * X ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ H0
    linear_combination XbZ + N.b * hX
  have h1 : N.k * X + (1 - N.J - N.c) * Z ≤ N.k := by
    rcases le_or_gt (1 - N.J - N.c) 0 with q | q
    · have h2 := mul_nonpos_of_nonpos_of_nonneg q Z0.le
      have h3 := mul_le_mul_of_nonneg_left X1 k0.le
      linarith
    · refine le_of_mul_le_mul_left ?_ b0
      have h2 := mul_le_mul_of_nonneg_left Xb k0.le
      have h3 := mul_le_mul_of_nonneg_left Zr q.le
      linarith
  have h2 : (1 - N.c - N.k) * X + N.J * Z ≤ N.J := by
    have h3 : 1 - N.c - N.k ≤ N.J * N.H := by
      linarith [L.e1, mul_pos c0 (sub_pos.2 s01)]
    have Z1 : Z ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ b0
      linarith
    rcases le_or_gt 0 X with q | q
    · have h4 := mul_le_mul_of_nonneg_right h3 q
      have h5 : N.J * N.H * X = N.J * (N.s0 - Z) := by rw [mul_assoc, hX]
      have h6 := mul_le_mul_of_nonneg_left s01.le J0.le
      linarith
    · have h4 := mul_neg_of_pos_of_neg ck' q
      have h5 := mul_le_mul_of_nonneg_left Z1 J0.le
      linarith
  have h3 : N.s0 ≤ N.H * X + Z := by linarith
  have main : N.c * N.m * (N.b - N.m) ≤ (N.b * (1 - N.k) - N.c * N.m) * (N.m - N.b * Z) :=
    le_of_eq (by linear_combination N.b * hZ)
  -- the view
  have W0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  have E0 : 0 < N.i * N.b - N.d := sub_pos.2 L.di
  obtain ⟨ρ1, hρ⟩ : ∃ ρ, (N.b * N.f - N.d * N.m) * (N.a - 1 - N.b * ρ) = N.K * N.m := by
    refine ⟨(N.a - 1 - N.K * N.m / (N.b * N.f - N.d * N.m)) / N.b, ?_⟩
    have := W0.ne'
    have := b0.ne'
    field_simp
    ring
  have ρ0 : 0 < ρ1 := by
    have Km : N.K * N.m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by unfold Nums.K; linarith) m0.le
    have q : N.a - 1 - N.b * ρ1 ≤ 0 := nonpos_of_mul_nonpos_right (hρ ▸ Km) W0
    exact pos_of_mul_pos_right (a := N.b) (by linarith) b0.le
  rcases le_or_gt ((N.i * N.b - N.d) * (N.a - N.m)) ((N.b * (1 - N.f) + N.d * (N.m - N.a)) * (1 + N.b * ρ1)) with v | v
  · exact J_behind' R L H0 r (ρ := ρ1) (X := X) (Z := Z) ρ0.le (.inr ⟨ab, hρ.le, v⟩) Z0 Zr Xb h1 h2 h3 main
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < ρ1 + t * -1 ∧
      0 < ((N.i * N.b - N.d) * (N.a - N.m) - (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (1 + N.b * ρ1))
        + t * ((N.b * (1 - N.f) + N.d * (N.m - N.a)) * N.b) :=
    (eventually_mem_nhdsWithin.mono fun _ h => h).and ((pos_near_line ρ0 _).and (pos_near_line (sub_pos.2 v) _))
  obtain ⟨t, t0, t1, t2⟩ := ev.exists
  refine J_behind' R L H0 r (ρ := ρ1 - t) (X := X) (Z := Z) (by linarith) (.inl ⟨e, ?_, ?_⟩) Z0 Zr Xb h1 h2 h3 main
  · have := mul_pos W0 (mul_pos b0 t0)
    linear_combination this - hρ
  · linear_combination t2

/-! ## The last part: `a < m < a f`, `d ≤ i + f - 1` -/

/-- `e = 0`: in the numbering `B A E D C Q P` a ring vertex lies in the plane of the apexes and another vertex. -/
theorem lastCoplanar (R : N.Ring x U V) (L : N.Label) (H0 : 0 < N.H) (r : N.m < N.b * N.s0) (S0 : N.b * N.s0 < N.H + N.m)
    (ck : N.c + N.k < 1) (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1)) (a1 : 1 < N.a) (am : N.a ≤ N.m) (af : N.m < N.a * N.f)
    (e : N.i + N.f = 1 + N.d) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have d0 := L.d0
  have c0 := L.c0
  obtain ⟨hij, hJ1⟩ := other_bounds L H0 r S0
  have u := u_neg a1 m0 b0 L.L0 K
  have c'0 : 0 < N.d * N.a / N.b := by positivity
  have d'0 : 0 < N.c * N.a / N.b := by positivity
  have b1 : N.a / N.m ≤ 1 := (div_le_one m0).2 am
  have bc : 1 < N.a / N.m * (N.f - N.d * N.m / N.b) + N.d * N.a / N.b := by
    have h : N.a / N.m * (N.f - N.d * N.m / N.b) + N.d * N.a / N.b = N.a * N.f / N.m := by field_simp; ring
    rw [h, one_lt_div m0]; exact af
  have km : (N.f - N.d * N.m / N.b) * (1 / N.m) <
      N.a / N.m * (N.f - N.d * N.m / N.b) + N.d * N.a / N.b + (N.i - N.d / N.b) - 1 := by
    have h : N.a / N.m * (N.f - N.d * N.m / N.b) + N.d * N.a / N.b + (N.i - N.d / N.b) - 1 - (N.f - N.d * N.m / N.b) * (1 / N.m)
        = (N.f * (N.a - 1) - (1 - N.i) * N.m) / N.m := by field_simp; ring
    exact sub_pos.1 (h ▸ div_pos (sub_pos.2 u) m0)
  have da : N.c * N.a / N.b * (N.b / N.m - 1) ≤ N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) := by
    have h : N.a / N.m * (1 - (N.k + N.c * N.m / N.b)) - N.c * N.a / N.b * (N.b / N.m - 1) = N.a * (1 - N.c - N.k) / N.m := by
      field_simp; ring
    exact sub_nonneg.1 (h ▸ div_nonneg (mul_nonneg a0.le (by linarith)) m0.le)
  have pl : N.d * N.a / N.b * (N.b / N.m - 1 - 1 / N.m) = N.a / N.m * (N.f - N.d * N.m / N.b + (N.i - N.d / N.b) - 1) := by
    have hf : N.f = 1 + N.d - N.i := by linarith
    rw [hf]; field_simp; ring
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  obtain ⟨v1, v2, v3⟩ := other_numbering (N := N) m0.ne' b0.ne' R.hm R.hA R.hB
  refine Loc.of_comp hσ (bipyWithRingVertexInPlaneOfApexesLocally (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1]
    ![U 0, U 4, U 3, U 2, U 1] (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b)
    (N.f - N.d * N.m / N.b) (N.d * N.a / N.b) (N.i - N.d / N.b)
    (EdgeViewOfABipyramid.rename R.b0 σ (by decide)) (EdgeViewOfABipyramid.rename R.b4 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b3 σ (by decide)) (EdgeViewOfABipyramid.rename R.b2 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b1 σ (by decide)) (EdgeViewOfABipyramid.rename R.a0 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a4 σ (by decide)) (EdgeViewOfABipyramid.rename R.a3 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a2 σ (by decide)) (EdgeViewOfABipyramid.rename R.a1 σ (by decide))
    v1 v2 v3 c'0 d'0 hij hJ1 b1 bc km da pl)

/-- `v = 0`, `e ≥ 0`: in the numbering `B C D E A Q P` a side of the ring is parallel to a face. -/
theorem lastParallel (R : N.Ring x U V) (L : N.Label) (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1)) (a1 : 1 < N.a) (f1 : 1 < N.f)
    (e : 1 + N.d ≤ N.i + N.f) (v : N.i * (N.a - N.m) = 1 - N.f) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have d0 := L.d0
  have u := u_neg a1 m0 b0 L.L0 K
  have w0 : 0 < N.i + N.f - 1 := by linarith
  have val : ∀ n : ℝ³, N.a * ⟪n, x 2 - x 3⟫ = ⟪n, x 5 - x 3⟫ - N.b * ⟪n, x 4 - x 3⟫ + N.m * ⟪n, x 6 - x 3⟫ ∧
      ⟪n, x 1 - x 3⟫ = N.i * ⟪n, x 5 - x 3⟫ - N.d * ⟪n, x 4 - x 3⟫ + N.f * ⟪n, x 6 - x 3⟫ := fun n =>
    ⟨by rw [valC R L, mul_inv_cancel_left₀ a0.ne'], by
      rw [R.hB]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]⟩
  have neg : ∀ n : ℝ³, ⟪n, x 3 - x 4⟫ = -⟪n, x 4 - x 3⟫ := fun n => by rw [← neg_sub, inner_neg_right]
  -- the face `BCQ`
  have k1 : ⟪V 1, x 3 - x 4⟫ = 0 := by
    have g0 : 0 < ⟪V 1, x 6 - x 3⟫ := by simpa using face_lt R.b1 3 6
    have h1 : ⟪V 1, x 1 - x 3⟫ = ⟪V 1, x 6 - x 3⟫ := by rw [face_eq R.b1 1 6]
    have h2 : ⟪V 1, x 2 - x 3⟫ = ⟪V 1, x 6 - x 3⟫ := by rw [face_eq R.b1 2 6]
    obtain ⟨c, b⟩ := val (V 1)
    rw [h2] at c
    rw [h1] at b
    have h : (N.i * N.b - N.d) * ⟪V 1, x 4 - x 3⟫ = 0 := by
      linear_combination -b + N.i * c - ⟪V 1, x 6 - x 3⟫ * v
    rw [neg, (mul_eq_zero.1 h).resolve_left (sub_pos.2 L.di).ne', neg_zero]
  -- the face `BCP`
  have k2 : 0 < ⟪U 1, x 3 - x 4⟫ := by
    have g0 : 0 < ⟪U 1, x 5 - x 3⟫ := by simpa using face_lt R.a1 3 5
    have h1 : ⟪U 1, x 1 - x 3⟫ = ⟪U 1, x 5 - x 3⟫ := by rw [face_eq R.a1 1 5]
    have h2 : ⟪U 1, x 2 - x 3⟫ = ⟪U 1, x 5 - x 3⟫ := by rw [face_eq R.a1 2 5]
    obtain ⟨c, b⟩ := val (U 1)
    rw [h2] at c
    rw [h1] at b
    have h : (N.b * N.f - N.d * N.m) * ⟪U 1, x 4 - x 3⟫ = ((1 - N.i) * N.m - N.f * (N.a - 1)) * ⟪U 1, x 5 - x 3⟫ := by
      linear_combination -N.m * b + N.f * c
    rw [neg, neg_pos]
    refine neg_of_mul_neg_right (a := N.b * N.f - N.d * N.m) ?_ (sub_pos.2 L.L0).le
    rw [h]; exact mul_neg_of_neg_of_pos (sub_neg.2 u) g0
  -- the face `ABQ`
  have k3 : ⟪V 0, x 3 - x 4⟫ < 0 := by
    have g0 : 0 < ⟪V 0, x 6 - x 3⟫ := by simpa using face_lt R.b0 3 6
    have h1 : ⟪V 0, x 0 - x 3⟫ = ⟪V 0, x 6 - x 3⟫ := by rw [face_eq R.b0 0 6]
    have h2 : ⟪V 0, x 1 - x 3⟫ = ⟪V 0, x 6 - x 3⟫ := by rw [face_eq R.b0 1 6]
    have ev := R.ev (V 0)
    have h3 := ev.2.1
    have h4 := ev.2.2
    rw [h1] at h3
    rw [h2] at h4
    have D : 0 < N.J * N.d + N.c * N.i := add_pos (mul_pos (L.i0.trans L.iJ) d0) (mul_pos L.c0 L.i0)
    have h : ⟪V 0, x 4 - x 3⟫ = N.s0 * ⟪V 0, x 6 - x 3⟫ := mul_left_cancel₀ D.ne' (by
      linear_combination N.J * h4 - N.i * h3 + N.J * ⟪V 0, x 6 - x 3⟫ * L.e2 - N.i * ⟪V 0, x 6 - x 3⟫ * L.e1)
    rw [neg, h, neg_neg_iff_pos]; exact mul_pos (L.s10.trans L.s01) g0
  -- the face `ABP`
  have k4 : ⟪U 0, x 3 - x 4⟫ < 0 := by
    obtain ⟨g0, e1, -⟩ := vals015 R L
    rw [neg, e1, neg_neg_iff_pos]; exact mul_pos L.s10 g0
  have t0 : 0 ≤ 1 - N.d / (N.i + N.f - 1) := sub_nonneg.2 ((div_le_one w0).2 (by linarith))
  have t1 : 1 - N.d / (N.i + N.f - 1) ≤ 1 := sub_le_self _ (div_nonneg d0.le w0.le)
  have rel : x 1 - (x 4 + (1 - N.d / (N.i + N.f - 1)) • (x 3 - x 4)) =
      N.f • (x 6 - (x 4 + (1 - N.d / (N.i + N.f - 1)) • (x 3 - x 4))) +
      N.i • (x 5 - (x 4 + (1 - N.d / (N.i + N.f - 1)) • (x 3 - x 4))) := by
    have key : ∀ {o p e g B : ℝ³}, B - o = N.i • (p - o) - N.d • (e - o) + N.f • (g - o) →
        B - (e + (1 - N.d / (N.i + N.f - 1)) • (o - e)) = N.f • (g - (e + (1 - N.d / (N.i + N.f - 1)) • (o - e))) +
          N.i • (p - (e + (1 - N.d / (N.i + N.f - 1)) • (o - e))) := fun {o p e g B} h => by
      have hB : B = o + (N.i • (p - o) - N.d • (e - o) + N.f • (g - o)) := by rw [← h]; abel
      have := w0.ne'
      subst hB; match_scalars <;> field_simp <;> ring
    exact key R.hB
  let σ : Fin 7 → Fin 7 := ![1, 2, 3, 4, 0, 6, 5]
  have hσ : Function.Injective σ := by decide
  exact Loc.of_comp hσ (bipyramidSideParallelToOneFaceLocally (fun i => x (σ i)) ![V 1, V 2, V 3, V 4, V 0]
    ![U 1, U 2, U 3, U 4, U 0] (1 - N.d / (N.i + N.f - 1)) N.f N.i
    (EdgeViewOfABipyramid.rename R.b1 σ (by decide)) (EdgeViewOfABipyramid.rename R.b2 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b3 σ (by decide)) (EdgeViewOfABipyramid.rename R.b4 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b0 σ (by decide)) (EdgeViewOfABipyramid.rename R.a1 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a2 σ (by decide)) (EdgeViewOfABipyramid.rename R.a3 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a4 σ (by decide)) (EdgeViewOfABipyramid.rename R.a0 σ (by decide))
    k1 k2 k3 k4 t0 t1 rel f1)

/-- The vector identities of the numbering `D E A B C P Q`. `q = i b - d`, `v = b f - d m`, `w = c (a - 1 - m) - b (J + k - 1)`. -/
theorem mirrorVectors {a b m i d f J c k D E q v w t : ℝ} {p e g C A B : ℝ³} (a0 : a ≠ 0) (b0 : b ≠ 0) (D0 : D ≠ 0)
    (E0 : E ≠ 0) (hD : D = b * (i + f - 1) - d * (1 + m - a)) (hE : E = (b * J + c) * D + w * q) (hq : q = i * b - d)
    (hv : v = b * f - d * m) (hw : w = c * (a - 1 - m) - b * (J + k - 1)) (ht : t = (a + b - m - 1) / D)
    (hm : p = a • C + b • e - m • g) (hA : A = J • p + c • e + k • g) (hB : B = i • p - d • e + f • g) :
    p - B = (b * D / E) • (A - B) + (b * D / E * (a * c / b - w * (a * d) / (b * D))) • (C - B)
        - (b * D / E * (k + c * m / b + w * v / (b * D))) • (g - B) ∧
      -B = (q / D) • (p - B) + (a * d / D) • (C - B) + (v / D) • (g - B) ∧
      e - B = (1 / b + t * q / b) • (p - B) - (a * (i + f - 1 - d) / D) • (C - B) + (m / b + t * v / b) • (g - B) := by
  have hC : C = a⁻¹ • (p - b • e + m • g) := by
    rw [hm]; match_scalars <;> field_simp <;> ring
  clear hm
  subst hC hA hB
  refine ⟨?_, ?_, ?_⟩
  · match_scalars <;> field_simp <;> (subst hE hD hq hv hw; ring)
  · match_scalars <;> field_simp <;> (subst hq hv hD; ring)
  · match_scalars <;> field_simp <;> (subst ht hq hv; field_simp; subst hD; ring)

/-- `e > 0`, `v > 0`: the numberings `B A E D C Q P` and `D E A B C P Q` both carry a label. -/
theorem lastMirror (R : N.Ring x U V) (L : N.Label) (H0 : 0 < N.H) (r : N.m < N.b * N.s0) (S0 : N.b * N.s0 < N.H + N.m)
    (ck : N.c + N.k < 1) (a1 : 1 < N.a) (am : N.a < N.m) (mb : N.m < N.b) (af : N.m < N.a * N.f)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (Y : 0 ≤ 1 - N.c - N.k + N.J * (N.m - N.b))
    (A3 : N.c * (N.a - 1 - N.m) < N.b * (N.J + N.k - 1)) (e : 1 + N.d < N.i + N.f) (v : N.i * (N.a - N.m) < 1 - N.f)
    (q : N.a * ((N.i - N.d) * N.k + N.f * (1 - N.J - N.c)) ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c)) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have d0 := L.d0
  have c0 := L.c0
  have k0 := L.k0
  have J0 := L.J0
  have i0 := L.i0
  have i1 : N.i < 1 := L.iJ.trans L.J1
  have V0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  have q0 : 0 < N.i * N.b - N.d := sub_pos.2 L.di
  have f1 : 1 < N.f := by
    have h : 0 < N.i * (N.m - N.a) := mul_pos i0 (sub_pos.2 am)
    by_contra! n
    have h1 : N.d < N.i := by linarith
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left a1.le N.m) i0.le
    have h3 := mul_le_mul_of_nonneg_left n a0.le
    linarith
  -- the label of the numbering `B A E D C Q P`
  obtain ⟨hij, hJ1⟩ := other_bounds L H0 r S0
  have c'0 : 0 < N.d * N.a / N.b := by positivity
  have d'0 : 0 < N.c * N.a / N.b := by positivity
  obtain ⟨s, hs'⟩ : ∃ s, N.a * N.H * s = N.H + N.m - N.b * N.s0 := ⟨_, mul_div_cancel₀ _ (mul_pos a0 H0).ne'⟩
  have s0 : 0 < s := by
    refine pos_of_mul_pos_right (a := N.a * N.H) ?_ (mul_pos a0 H0).le
    rw [hs']; linarith
  have X1 : N.b - N.b * N.k - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e1
  have X2 : N.b - N.b * N.f + N.d * N.m = N.b * N.i * N.H - N.d * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e2
  have es' : s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b))) =
      (1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b) := by
    refine mul_left_cancel₀ (mul_pos (mul_pos b0 b0) H0).ne' ?_
    have h : N.b * N.b * N.H * (s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b)))) =
        N.a * N.H * s * (N.d * (N.b - N.b * N.k - N.c * N.m) + N.c * (N.b - N.b * N.f + N.d * N.m)) := by field_simp; ring
    have h' : N.b * N.b * N.H * ((1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b)) =
        N.H * ((N.b - N.b * N.f + N.d * N.m) * (N.J * N.b + N.c) - (N.b - N.b * N.k - N.c * N.m) * (N.i * N.b - N.d)) := by field_simp; ring
    rw [h, h', hs', X1, X2]; ring
  have bs' : N.a / N.m * s < 1 / N.m := by
    refine lt_of_mul_lt_mul_left (a := N.m * N.H) ?_ (mul_pos m0 H0).le
    have h : N.m * N.H * (N.a / N.m * s) = N.a * N.H * s := by field_simp
    have h' : N.m * N.H * (1 / N.m) = N.H := by field_simp
    rw [h, h', hs']; linarith
  have l1 : (N.b / N.m - 1) * (N.J + N.c / N.b) ≤ (1 - (N.k + N.c * N.m / N.b)) * (1 / N.m) := by
    have h : (1 - (N.k + N.c * N.m / N.b)) * (1 / N.m) - (N.b / N.m - 1) * (N.J + N.c / N.b)
        = (1 - N.c - N.k + N.J * (N.m - N.b)) / N.m := by field_simp; ring
    exact sub_nonneg.1 (h ▸ div_nonneg Y m0.le)
  have l2 : (N.k + N.c * N.m / N.b) * (1 / N.m - N.b / N.m + 1) ≤ N.J + N.c / N.b - 1 + (N.k + N.c * N.m / N.b) := by
    have h : N.J + N.c / N.b - 1 + (N.k + N.c * N.m / N.b) - (N.k + N.c * N.m / N.b) * (1 / N.m - N.b / N.m + 1)
        = -((1 - N.b) * N.k + N.m * (1 - N.J - N.c)) / N.m := by field_simp; ring
    exact sub_nonneg.1 (h ▸ div_nonneg (by linarith) m0.le)
  have l3 : N.c * N.a / N.b + 1 < N.k + N.c * N.m / N.b + (N.J + N.c / N.b) := by
    have h : N.k + N.c * N.m / N.b + (N.J + N.c / N.b) - (N.c * N.a / N.b + 1)
        = (N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) / N.b := by field_simp; ring
    exact sub_pos.1 (h ▸ div_pos (sub_pos.2 A3) b0)
  -- the numbers of the numbering `D E A B C P Q`
  obtain ⟨D, hD⟩ : ∃ D, D = N.b * (N.i + N.f - 1) - N.d * (1 + N.m - N.a) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = N.i * N.b - N.d := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = N.b * N.f - N.d * N.m := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (N.b * N.J + N.c) * D + w * Q := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (N.a + N.b - N.m - 1) / D := ⟨_, rfl⟩
  have Q0 : 0 < Q := hQ ▸ q0
  have W0 : 0 < W := hW ▸ V0
  have D0 : 0 < D := by
    have h : D = N.b * (N.i + N.f - 1 - N.d) + N.d * (N.a + N.b - N.m - 1) := by rw [hD]; ring
    rw [h]; exact add_pos (mul_pos b0 (by linarith)) (mul_pos d0 (by linarith))
  have t0 : 0 < t := ht ▸ div_pos (by linarith) D0
  have M0 : N.b * (1 - N.f) + N.d * (N.m - N.a) < 0 := by
    have h : (N.b * (1 - N.f) + N.d * (N.m - N.a)) * N.f = -(N.d * (N.a * N.f - N.m) + (N.b * N.f - N.d * N.m) * (N.f - 1)) := by ring
    refine neg_of_mul_neg_left (b := N.f) ?_ (zero_lt_one.trans f1).le
    rw [h, neg_neg_iff_pos]
    exact add_pos (mul_pos d0 (sub_pos.2 af)) (mul_pos V0 (sub_pos.2 f1))
  have v' : 0 < 1 - N.f - N.i * (N.a - N.m) := by linarith
  -- the face `BCQ` hides `A`
  have E0 : 0 < E := by
    have g0 : 0 < ⟪V 1, x 6 - x 3⟫ := by simpa using face_lt R.b1 3 6
    have h1 : ⟪V 1, x 1 - x 3⟫ = ⟪V 1, x 6 - x 3⟫ := by rw [face_eq R.b1 1 6]
    have h2 : ⟪V 1, x 2 - x 3⟫ = ⟪V 1, x 6 - x 3⟫ := by rw [face_eq R.b1 2 6]
    have h3 : ⟪V 1, x 0 - x 3⟫ < ⟪V 1, x 6 - x 3⟫ := face_lt R.b1 0 6
    have c : N.a * ⟪V 1, x 2 - x 3⟫ = ⟪V 1, x 5 - x 3⟫ - N.b * ⟪V 1, x 4 - x 3⟫ + N.m * ⟪V 1, x 6 - x 3⟫ := by
      rw [valC R L, mul_inv_cancel_left₀ a0.ne']
    have b : ⟪V 1, x 1 - x 3⟫ = N.i * ⟪V 1, x 5 - x 3⟫ - N.d * ⟪V 1, x 4 - x 3⟫ + N.f * ⟪V 1, x 6 - x 3⟫ := by
      rw [R.hB]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
    have a : ⟪V 1, x 0 - x 3⟫ = N.J * ⟪V 1, x 5 - x 3⟫ + N.c * ⟪V 1, x 4 - x 3⟫ + N.k * ⟪V 1, x 6 - x 3⟫ := by
      rw [R.hA]; simp only [inner_add_right, real_inner_smul_right]
    rw [h2] at c
    rw [h1] at b
    rw [a] at h3
    have he : Q * ⟪V 1, x 4 - x 3⟫ = (1 - N.f - N.i * (N.a - N.m)) * ⟪V 1, x 6 - x 3⟫ := by
      rw [hQ]; linear_combination -b + N.i * c
    have id : E * ⟪V 1, x 6 - x 3⟫ = N.b * Q * (⟪V 1, x 6 - x 3⟫ -
        (N.J * ⟪V 1, x 5 - x 3⟫ + N.c * ⟪V 1, x 4 - x 3⟫ + N.k * ⟪V 1, x 6 - x 3⟫)) := by
      have p : ⟪V 1, x 5 - x 3⟫ = (N.a - N.m) * ⟪V 1, x 6 - x 3⟫ + N.b * ⟪V 1, x 4 - x 3⟫ := by linear_combination -c
      have E1 : E = N.b * (Q * (1 - N.k - N.J * (N.a - N.m)) - (N.b * N.J + N.c) * (1 - N.f - N.i * (N.a - N.m))) := by
        rw [hE, hD, hw, hQ]; ring
      rw [p, E1]; linear_combination N.b * (N.b * N.J + N.c) * he
    refine pos_of_mul_pos_left (b := ⟪V 1, x 6 - x 3⟫) ?_ g0.le
    rw [id]; exact mul_pos (mul_pos b0 Q0) (sub_pos.2 h3)
  have a''0 : 0 < N.b * D / E := div_pos (mul_pos b0 D0) E0
  have hJ : Q / D - (1 / N.b + t * Q / N.b) = (1 - N.f - N.i * (N.a - N.m)) / D := by
    rw [ht]; field_simp; rw [hD, hQ]; ring
  have iJ'' : 1 / N.b + t * Q / N.b < Q / D := sub_pos.1 (hJ ▸ div_pos v' D0)
  have J1'' : Q / D < 1 := by
    rw [div_lt_one D0]
    have h : D - Q = -(N.b * (1 - N.f) + N.d * (N.m - N.a)) := by rw [hD, hQ]; ring
    linarith
  have s''0 : 0 < (N.a * N.f - N.m) / (N.a * (N.f - 1)) := div_pos (sub_pos.2 af) (mul_pos a0 (sub_pos.2 f1))
  have es'' : (N.a * N.f - N.m) / (N.a * (N.f - 1)) *
        (N.a * N.d / D * (1 - (1 / N.b + t * Q / N.b)) + N.a * (N.i + N.f - 1 - N.d) / D * (1 - Q / D)) =
      (1 - Q / D) * (N.m / N.b + t * W / N.b) - (1 - (1 / N.b + t * Q / N.b)) * (W / D) := by
    have := (sub_pos.2 f1).ne'
    have := D0.ne'
    rw [ht]; field_simp; rw [hQ, hW, hD]; ring
  have bs'' : N.b * D / E * (N.a * N.c / N.b - w * (N.a * N.d) / (N.b * D)) * ((N.a * N.f - N.m) / (N.a * (N.f - 1))) <
      N.b * D / E * (N.k + N.c * N.m / N.b + w * W / (N.b * D)) := by
    have P : 0 < N.f * (1 - N.J) - (1 - N.i) * N.k := by
      have h : 0 < N.s1 * (N.c * (1 - N.i) + N.d * (1 - N.J)) := mul_pos L.s10 (Label.den L)
      rw [L.es] at h; linarith
    have id : (N.k + N.c * N.m / N.b + w * W / (N.b * D)) - (N.a * N.c / N.b - w * (N.a * N.d) / (N.b * D)) *
          ((N.a * N.f - N.m) / (N.a * (N.f - 1))) =
        (-(N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.f * (1 - N.J) - (1 - N.i) * N.k)
          + (1 - N.f - N.i * (N.a - N.m)) * (N.d * N.k + N.c * N.f)) / (D * (N.f - 1)) := by
      have := (sub_pos.2 f1).ne'
      have := D0.ne'
      field_simp; rw [hw, hW, hD]; ring
    rw [mul_assoc]
    refine mul_lt_mul_of_pos_left (sub_pos.1 (id ▸ div_pos ?_ (mul_pos D0 (sub_pos.2 f1)))) a''0
    exact add_pos (mul_pos (neg_pos.2 M0) P) (mul_pos v' (add_pos (mul_pos d0 k0) (mul_pos c0 (zero_lt_one.trans f1))))
  have m1 : (N.b * D / E - 1) * (N.m / N.b + t * W / N.b) ≤
      (1 - (1 / N.b + t * Q / N.b)) * (N.b * D / E * (N.k + N.c * N.m / N.b + w * W / (N.b * D))) := by
    have id : (1 - (1 / N.b + t * Q / N.b)) * (N.b * D / E * (N.k + N.c * N.m / N.b + w * W / (N.b * D)))
          - (N.b * D / E - 1) * (N.m / N.b + t * W / N.b)
        = (((1 - N.b) * N.k + N.m * (1 - N.J - N.c)) - N.a * ((N.i - N.d) * N.k + N.f * (1 - N.J - N.c))) * (N.b / E) := by
      have := D0.ne'
      have := E0.ne'
      rw [ht]; field_simp; rw [hE, hw, hW, hQ, hD]; ring
    exact sub_nonneg.1 (id ▸ mul_nonneg (sub_nonneg.2 q) (div_nonneg b0.le E0.le))
  have m2 : (1 / N.b + t * Q / N.b) * (N.b * D / E * (N.k + N.c * N.m / N.b + w * W / (N.b * D)) - N.b * D / E + 1) ≤
      N.m / N.b + t * W / N.b - 1 + (1 / N.b + t * Q / N.b) := by
    have id : N.m / N.b + t * W / N.b - 1 + (1 / N.b + t * Q / N.b)
          - (1 / N.b + t * Q / N.b) * (N.b * D / E * (N.k + N.c * N.m / N.b + w * W / (N.b * D)) - N.b * D / E + 1)
        = (N.a * (N.i * (1 - N.c - N.k) + N.J * (N.f - N.d)) - (1 - N.c - N.k + N.J * (N.m - N.b))) * (N.b / E) := by
      have := D0.ne'
      have := E0.ne'
      rw [ht]; field_simp; rw [hE, hw, hW, hQ, hD]; ring
    have w0 : 0 < 1 - N.c - N.k := by linarith
    have wJ : 1 - N.c - N.k < N.J := by linarith [L.R1, mul_le_of_le_one_right c0.le L.s11.le]
    have h1 : 1 - N.c - N.k ≤ N.i * (1 - N.c - N.k) + N.J * (N.f - N.d) := by
      have h2 := mul_le_mul_of_nonneg_left (show 1 - N.i ≤ N.f - N.d by linarith) J0.le
      have h3 := mul_le_mul_of_nonneg_right wJ.le (sub_pos.2 i1).le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 a0.le
    have h3 := le_mul_of_one_le_left w0.le a1.le
    have h4 := mul_nonpos_of_nonneg_of_nonpos J0.le (sub_neg.2 mb).le
    exact sub_nonneg.1 (id ▸ mul_nonneg (by linarith) (div_nonneg b0.le E0.le))
  have d1 : N.a * (N.i + N.f - 1 - N.d) / D + 1 < 1 / N.b + t * Q / N.b + (N.m / N.b + t * W / N.b) := by
    have id : 1 / N.b + t * Q / N.b + (N.m / N.b + t * W / N.b) - (N.a * (N.i + N.f - 1 - N.d) / D + 1) = t := by
      have := D0.ne'
      rw [ht]; field_simp; rw [hW, hQ, hD]; ring
    linarith
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  obtain ⟨v1, v2, v3⟩ := other_numbering (N := N) m0.ne' b0.ne' R.hm R.hA R.hB
  obtain ⟨w1, w2, w3⟩ := mirrorVectors (C := x 2 - x 3) a0.ne' b0.ne' D0.ne' E0.ne' hD hE hQ hW hw ht R.hm R.hA R.hB
  simp only [sub_sub_sub_cancel_right] at w1 w3
  rw [neg_sub] at w2
  simp only [sub_sub_sub_cancel_right] at w2
  have l7 : LabelOnABipyramid (fun i => x (σ i)) (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b)
      (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b) (N.i - N.d / N.b) s :=
    ⟨v1, v2, v3, c'0, d'0, hij, hJ1, es', s0, bs', l1, l2, l3⟩
  have l12 : LabelOnABipyramid ((fun i => x (σ i)) ∘ ![3, 2, 1, 0, 4, 6, 5]) (N.b * D / E)
      (N.b * D / E * (N.a * N.c / N.b - w * (N.a * N.d) / (N.b * D)))
      (N.b * D / E * (N.k + N.c * N.m / N.b + w * W / (N.b * D))) (1 / N.b + t * Q / N.b) (N.a * (N.i + N.f - 1 - N.d) / D)
      (N.m / N.b + t * W / N.b) (Q / D) (N.a * N.d / D) (W / D) ((N.a * N.f - N.m) / (N.a * (N.f - 1))) :=
    ⟨w1, w2, w3, div_pos (mul_pos a0 d0) D0, div_pos (mul_pos a0 (by linarith)) D0, iJ'', J1'', es'', s''0, bs'', m1, m2, d1⟩
  exact Loc.of_comp hσ (bipyramidWithTwoMirrorLabelsLocally (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1]
    ![U 0, U 4, U 3, U 2, U 1] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (EdgeViewOfABipyramid.rename R.b0 σ (by decide)) (EdgeViewOfABipyramid.rename R.b4 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b3 σ (by decide)) (EdgeViewOfABipyramid.rename R.b2 σ (by decide))
    (EdgeViewOfABipyramid.rename R.b1 σ (by decide)) (EdgeViewOfABipyramid.rename R.a0 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a4 σ (by decide)) (EdgeViewOfABipyramid.rename R.a3 σ (by decide))
    (EdgeViewOfABipyramid.rename R.a2 σ (by decide)) (EdgeViewOfABipyramid.rename R.a1 σ (by decide)) l7 l12)

/-- **The part that `classY_of_rest` leaves open.** -/
theorem restY (R : N.Ring x U V) (L : N.Label) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (Y : 0 ≤ 1 - N.c - N.k + N.J * (N.m - N.b)) (ck : N.c + N.k < 1)
    (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1)) (mb : N.m < N.b) (z0 : N.m < N.b * N.s0) (M : N.b * (1 - N.f) + N.d * (N.m - N.a) ≤ 0)
    (v : N.i * (N.a - N.m) ≤ 1 - N.f)
    (cases : (N.a < N.m ∧ N.c * (N.a - 1 - N.m) < N.b * (N.J + N.k - 1)) ∨ (N.a = N.m ∧ N.f = 1 ∧ N.i ≤ N.d)) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have c0 := L.c0
  have k0 := L.k0
  have J0 := L.J0
  have d0 := L.d0
  have i0 := L.i0
  have i1 : N.i < 1 := L.iJ.trans L.J1
  have s01 := s0_lt_one_of_faces R L
  have H0 := apexHeight_pos L.J0 L.c0 s01 L.e1 ck
  have H1 := L.H1
  have s00 : 0 < N.s0 := L.s10.trans L.s01
  have a1 := NarrowB.a_gt_one L K
  have nH : N.J * (N.b - N.m) < N.J * N.H := by linarith [L.e1, mul_pos c0 (sub_pos.2 s01)]
  have bH : N.b < N.m + N.H := by
    have := lt_of_mul_lt_mul_left nH J0.le
    linarith
  have n1 : N.b - N.m < 1 := by linarith
  have S0 : N.b * N.s0 < N.H + N.m := by
    have h1 := mul_pos b0 (sub_pos.2 s01)
    have := lt_of_mul_lt_mul_left nH J0.le
    linarith
  have ia : 1 < N.i * N.a := by
    have h1 : N.d < N.i * N.b := L.di
    have h2 := mul_lt_mul_of_pos_right h1 (sub_pos.2 a1)
    have h3 : N.b * (1 - N.i) < N.b * (N.i * (N.a - 1)) := by linarith
    have := lt_of_mul_lt_mul_left h3 b0.le
    linarith
  have kJ := k_lt J0 c0 k0 H1 s01 L.e1 X Y
  have ab : 1 + N.m < N.a + N.b := by linarith
  have fim : N.f < N.i * N.m := by linarith
  have bqc : 0 < N.b * (1 - N.k) - N.c * N.m := by
    have e : N.b * (1 - N.k) - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e1
    rw [e]; exact add_pos (mul_pos (mul_pos b0 J0) H0) (mul_pos c0 (sub_pos.2 z0))
  have W0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  have K0 : N.K ≤ 0 := by unfold Nums.K; linarith
  -- the test on the short edge needs only `G < 0`
  have T : N.c * (N.a - 1) < N.b * N.J → N.K * (N.b * (1 - N.k) - N.c * N.m) < (N.b * N.f - N.d * N.m) * (N.b * N.J - N.c * (N.a - 1)) :=
    fun G => lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg K0 bqc.le) (mul_pos W0 (sub_pos.2 G))
  rcases cases with ⟨am, A3⟩ | ⟨am, f1, id⟩
  · have G : N.c * (N.a - 1) < N.b * N.J := by
      have e : N.b * (N.J + N.k - 1) + N.c * N.m = N.b * N.J - (N.b * (1 - N.k) - N.c * N.m) := by ring
      linarith
    rcases le_or_gt N.s0 N.H with Hs | Hs
    · have e : N.i + N.f < 1 + N.d := by
        by_contra! q
        have hid : N.d ≤ N.i := by
          have h1 : N.i * (1 - N.H) - N.d * (1 - N.s0) = N.i + N.f - 1 - N.d := by linear_combination -L.e2
          by_contra! h2
          have h3 := mul_lt_mul_of_pos_right h2 (sub_pos.2 s01)
          have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_left Hs 1) i0.le
          linarith
        have h1 : N.f ≤ 1 := by
          have h2 := mul_le_mul_of_nonneg_right hid s00.le
          have h3 := mul_le_mul_of_nonneg_left Hs i0.le
          linarith [L.e2]
        have h2 := mul_nonneg b0.le (sub_nonneg.2 h1)
        have h3 := mul_pos d0 (sub_pos.2 am)
        linarith
      have W2 := lemmaW b0 m0 J0 c0 a1 s01 L.e1 (by
          linarith [mul_lt_mul_of_pos_right L.iJ a0]) Hs mb z0 Y A3.le
      exact behindAbove R L H0 z0 mb ck a1 K e ab Hs s01 X W2
    rcases le_or_gt (N.a * N.f) N.m with af | af
    · exact labelEdge R L H0 z0 S0 ck a1 am M af ia Hs s01 n1 bH kJ
    rcases lt_or_ge (N.i + N.f) (1 + N.d) with e | e
    · have hp : 1 - N.H < N.b * (1 - N.s0) := by
        have h1 : N.i * (1 - N.H) < N.d * (1 - N.s0) := by linarith [L.e2]
        have h2 := mul_lt_mul_of_pos_right L.di (sub_pos.2 s01)
        have h3 : N.i * (1 - N.H) < N.i * (N.b * (1 - N.s0)) := by linarith
        exact lt_of_mul_lt_mul_left h3 i0.le
      exact heightShort R L H0 z0 S0 ck a1 am.le e M af.le fim (T G)
        (test_below b0 J0 c0 s01 L.e1 z0 n1 hp A3 mb)
    rcases lt_or_ge ((1 - N.b) * N.k + N.m * (1 - N.J - N.c)) (N.a * ((N.i - N.d) * N.k + N.f * (1 - N.J - N.c))) with q | q
    · exact sideFour R L ck ab e af ia q mb
    rcases e.eq_or_lt with e0 | e0
    · exact lastCoplanar R L H0 z0 S0 ck K a1 am.le af e0.symm
    rcases v.eq_or_lt with v0 | v0
    · refine lastParallel R L K a1 ?_ e v0
      by_contra! n
      have h1 : N.d < N.i := by linarith
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left a1.le N.m) i0.le
      have h3 := mul_le_mul_of_nonneg_left n a0.le
      linarith [mul_pos i0 (sub_pos.2 am)]
    exact lastMirror R L H0 z0 S0 ck a1 am mb af X Y A3 e0 v0 q
  rcases id.lt_or_eq with id | id
  swap
  · exact shadowTie R L K a1 X kJ am.symm f1 id
  have e : N.i + N.f < 1 + N.d := by linarith
  have Hs : N.s0 < N.H := by
    have h1 : N.i * N.H = N.d * N.s0 := by linarith [L.e2]
    have h2 := mul_lt_mul_of_pos_right id s00
    exact lt_of_mul_lt_mul_left (by linarith : N.i * N.s0 < N.i * N.H) i0.le
  have G : N.c * (N.a - 1) < N.b * N.J := by
    by_contra! h
    have h1 : N.d * (N.m - 1 + N.b * N.s0 / N.H) ≥ N.b := by
      have h2 : N.i = N.d * N.s0 / N.H := by
        rw [eq_div_iff H0.ne']; linarith [L.e2]
      have h3 : N.b * (1 - N.d * N.s0 / N.H) ≤ N.d * (N.m - 1) := by rw [← h2, am.symm]; exact K
      have e : N.d * (N.m - 1 + N.b * N.s0 / N.H) - N.b = N.d * (N.m - 1) - N.b * (1 - N.d * N.s0 / N.H) := by ring
      linarith
    have h4 : N.d * N.s0 < N.J * N.H := by
      have h5 := mul_lt_mul_of_pos_right L.iJ H0
      linarith [L.e2]
    have h6 : N.b * N.s0 < N.J * (N.H * (N.m - 1) + N.b * N.s0) := by
      have h7 := mul_le_mul_of_nonneg_right h1 (mul_pos H0 s00).le
      have e : N.d * (N.m - 1 + N.b * N.s0 / N.H) * (N.H * N.s0) = N.d * N.s0 * (N.H * (N.m - 1) + N.b * N.s0) := by
        field_simp
      have h8 : 0 < N.H * (N.m - 1) + N.b * N.s0 :=
        add_pos (mul_pos H0 (sub_pos.2 (am ▸ a1))) (mul_pos b0 s00)
      have h9 := mul_lt_mul_of_pos_right h4 h8
      refine lt_of_mul_lt_mul_left (a := N.H) ?_ H0.le
      linarith
    have h10 : N.b * N.J * N.s0 ≤ N.c * N.s0 * (N.m - 1) := by
      rw [am] at h
      have := mul_le_mul_of_nonneg_right h s00.le
      linarith
    have h11 : N.c * N.s0 < 1 - N.J * N.H := by linarith [L.e1]
    have h12 := mul_lt_mul_of_pos_right h11 (sub_pos.2 (am ▸ a1 : 1 < N.m))
    have h13 := mul_pos (sub_pos.2 (am ▸ a1 : 1 < N.m)) (show (0 : ℝ) < 1 by norm_num)
    linarith
  refine heightShort R L H0 z0 S0 ck a1 am.le e M (by rw [f1, mul_one]; exact am.ge) fim (T G) ?_
  rw [am, sub_self, mul_zero, sub_zero]
  exact test_tie b0 m0 J0 c0 H0 s01 L.e1 z0 mb L.R1 L.mb Hs

/-- The face `045` seen and `046` not, `c + k < 1`. -/
theorem classY (R : N.Ring x U V) (L : N.Label) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (Y : 0 ≤ 1 - N.c - N.k + N.J * (N.m - N.b)) (mb : N.m ≤ N.b) (ck : N.c + N.k < 1) : Loc x :=
  classY_of_rest R L X Y mb ck fun K mb z0 M v cases => restY R L X Y ck K mb z0 M v cases

end OneFaceHidden

theorem bipyramid_locallyRupert_of_first_face_seen {a b m i d f J c k H s0 s1 : ℝ} (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1)
    (X : (1 - b) * k + m * (1 - J - c) < 0) (Y : 0 ≤ 1 - c - k + J * (m - b)) (mb : m ≤ b) (ck : c + k < 1) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  exact OneFaceHidden.classY R L X Y mb ck

end MinimalityExtra.PentagonalBipyramid
