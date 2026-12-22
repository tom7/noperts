module

public import Minimality.Cell2Up025
public import Minimality.A585
public import Minimality.A589

@[expose] public section

/-!
# u36t: the edge-23 view `b = x3 - x2` on the R16-tie `σ6 < 0` slice (Cell 1)

At the `pi24` mirror this is the bank view `m.view.u36` (`u = Y3 - Y6`, tilt `Y0 - Y6`): in the labels of `x`,
`b = x3 - x2`, tilt `d1 = x0 - x2`.  Facets `235`, `236` are edge-on at `b`.  Facet signs at `b` are metric-free
(`⟪N_t, x3 - x2⟫ = f_t(x3) - f_t(x2)`): `0345`, `346` UP, `012`, `025`, `126` DOWN, `016` UP iff `q < 1`
(lex UP at `q = 1` by the tilt), `235`, `236` lex DOWN by the tilt.  Rim `1-0-5-3-6`
(`U = {016, 0345, 346}`, `D = {012, 025, 126, 235, 236}`); `RobUni` needs `z0 < z5 < z3` and `z1 < z6` at `b`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split

namespace Minimality.U36

variable {x : Fin 7 → ℝ³}

/-! ## Facet signs at `b = x3 - x2` -/

theorem nb_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, x 3 - x 2⟫ = F.f t (x 3) - F.f t (x 2) := (F.hN t _ _).symm

theorem nd_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, x 0 - x 2⟫ = F.f t (x 0) - F.f t (x 2) := (F.hN t _ _).symm

/-- `016` at `b`: `f_016(x3) - f_016(x2) = (1 - q) (-f_016(x2))`. -/
theorem n1_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, x 3 - x 2⟫ = (1 - oblX2 x 3) * -F.f 1 (x 2) := by
  have e := C2E36.f_rep F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e
  rw [nb_eq]
  linear_combination e

/-- `016` lex UP at `(b, x0 - x2)` for `q ≤ 1`. -/
theorem n1_lex (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) :
    LexPos3 ⟪F.N 1, x 3 - x 2⟫ ⟪F.N 1, x 0 - x 2⟫ ⟪F.N 1, (0 : ℝ³)⟫ := by
  have h2 := F.neg 1 2 (by decide)
  rcases hq.lt_or_eq with hq | hq
  · left; rw [n1_eq]; exact mul_pos (by linarith) (by linarith)
  · right; refine ⟨by rw [n1_eq, hq]; ring, Or.inl ?_⟩
    rw [nd_eq, F.zero 1 0 (by decide)]; linarith

theorem n3_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 3 - x 2⟫ := by
  rw [nb_eq, F.zero 3 3 (by decide)]; linarith [F.neg 3 2 (by decide)]

theorem n8_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 3 - x 2⟫ := by
  rw [nb_eq, F.zero 8 3 (by decide)]; linarith [F.neg 8 2 (by decide)]

theorem n0_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, x 3 - x 2⟫ < 0 := by
  rw [nb_eq, F.zero 0 2 (by decide)]; linarith [F.neg 0 3 (by decide)]

theorem n2_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 3 - x 2⟫ < 0 := by
  rw [nb_eq, F.zero 2 2 (by decide)]; linarith [F.neg 2 3 (by decide)]

theorem n5_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, x 3 - x 2⟫ < 0 := by
  rw [nb_eq, F.zero 5 2 (by decide)]; linarith [F.neg 5 3 (by decide)]

/-- `235`, `236` (`t = 6, 7`): edge-on at `b`, DOWN at the tilt `x0 - x2`. -/
theorem nEdge_lex (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h2 : 2 ∈ s0x_S24 t) (h3 : 3 ∈ s0x_S24 t)
    (h0 : 0 ∉ s0x_S24 t) :
    LexPos3 (-⟪F.N t, x 3 - x 2⟫) (-⟪F.N t, x 0 - x 2⟫) (-⟪F.N t, (0 : ℝ³)⟫) := by
  right
  refine ⟨by rw [nb_eq, F.zero t 3 h3, F.zero t 2 h2]; ring, Or.inl ?_⟩
  rw [nd_eq, F.zero t 2 h2]; linarith [F.neg t 0 h0]

/-! ## The rim `1-0-5-3-6` -/

/-- The rim `1 - 0 - 5 - 3 - 6`. -/
def c10536 : ZMod 5 → Fin 7 := ![1, 0, 5, 3, 6]

theorem c10536_inj : Function.Injective c10536 := by decide

theorem c10536_cyc : S0xCycUD s0x_S24 c10536 {1, 3, 8} {0, 2, 5, 6, 7} := by decide +kernel

/-! ## The closer -/

/-- **Edge-23 view** (`m.view.u36` at the `pi24` mirror): `q ≤ 1` and the three depth rows `z0 < z5`, `z5 < z3`,
`z1 < z6` at `b = x3 - x2` give `LexAny`. -/
theorem e23_lexAny (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1)
    (h05 : ⟪x 0, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫) (h53 : ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫)
    (h16 : ⟪x 1, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num : 4 ≤ 5) c10536_inj c10536_cyc (x 3 - x 2) (x 0 - x 2) 0
    ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact n1_lex F hq
    · exact Or.inl (n3_pos F)
    · exact Or.inl (n8_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (n0_neg F))
    · exact Or.inl (neg_pos.2 (n2_neg F))
    · exact Or.inl (neg_pos.2 (n5_neg F))
    · exact nEdge_lex F 6 (by decide) (by decide) (by decide)
    · exact nEdge_lex F 7 (by decide) (by decide) (by decide)
  · -- c = 1, 0, 5, 3, 6: z(c1) = z0 < z(c2) = z5 < z(c3) = z3, z(c0) = z1 < z(c4) = z6
    exact C2Up025.robUni5_path h05 h53 h16


/-! ## The depth rows `z1 < z6`, `z5 < z3` at `b` (pure cores)

Signed frame Gram entries `G00 G11 G22 G01 G02 G12` (`e0, e2, e6 = x0 - x1, x2 - x1, x6 - x1`), `D = a q - b p`,
`W = p (1 - c) - a (1 - r)`.  Rows used: R16's `346` sign at `V126` in the form `D (G11 - G12) < W (G22 - G12)`
(`n8row`), `h7 : Vv < Uu ω3` (`G00 - G02 < ω3 (G22 - G02)`), the fourth hole row (`hole4`), OB1 and the tie. -/

/-- R16's `346` sign at `V126` as a linear row in the Gram entries. -/
theorem n8row_core {G11 G22 G12 n1 k D W : ℝ} (hk : 0 < k) (hD : 0 < D) (hnk : D * n1 = -W * k)
    (hr16 : (G22 - G12) * n1 + (G11 - G12) * k < 0) : D * (G11 - G12) < W * (G22 - G12) := by
  have e : D * ((G22 - G12) * n1 + (G11 - G12) * k) = k * (D * (G11 - G12) - W * (G22 - G12)) := by
    linear_combination (G22 - G12) * hnk
  have h1 : D * ((G22 - G12) * n1 + (G11 - G12) * k) < 0 := mul_neg_of_pos_of_neg hD hr16
  rw [e] at h1
  have := neg_of_mul_neg_right h1 hk.le
  linarith

/-- An instance of `n8row_core` (`k = D = 1`, `W = 2`, `n1 = -2`, `G11 = G22 = 1`, `G12 = 0`). -/
example : (1 : ℝ) * (1 - 0) < 2 * (1 - 0) :=
  n8row_core (G11 := 1) (G22 := 1) (G12 := 0) (n1 := -2) (k := 1) (D := 1) (W := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **`z1 < z6` at `b`**: `⟪x6 - x1, x3 - x2⟫ = p G02 + (q - 1) G12 + r G22 > 0` from `n8row` and the shape sign
`W (p + q + r - 1) ≤ r D` (certificate `W T = r n8row + r D G11 + (r D - W (p + q + r - 1)) (-G02)`). -/
theorem z61_core {G11 G22 G02 G12 p q r D W : ℝ} (hr : 0 < r) (hD : 0 < D) (hG11 : 0 ≤ G11) (hG22 : 0 ≤ G22)
    (h02 : G02 ≤ 0) (htie : G02 = G12) (hn8 : D * (G11 - G12) < W * (G22 - G12))
    (hs : W * (p + q + r - 1) ≤ r * D) : 0 < p * G02 + (q - 1) * G12 + r * G22 := by
  subst htie
  have hW : 0 < W := by
    by_contra hW
    have h1 : 0 ≤ D * (G11 - G02) := mul_nonneg hD.le (by linarith)
    have h2 : W * (G22 - G02) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hW) (by linarith)
    linarith
  have key : W * (p * G02 + (q - 1) * G02 + r * G22) =
      r * (W * (G22 - G02) - D * (G11 - G02)) + r * D * G11 + (r * D - W * (p + q + r - 1)) * (-G02) := by ring
  have t1 : 0 < r * (W * (G22 - G02) - D * (G11 - G02)) := mul_pos hr (by linarith)
  have t2 : 0 ≤ r * D * G11 := mul_nonneg (mul_nonneg hr.le hD.le) hG11
  have t3 : 0 ≤ (r * D - W * (p + q + r - 1)) * (-G02) := mul_nonneg (by linarith) (by linarith)
  have : 0 < W * (p * G02 + (q - 1) * G02 + r * G22) := by rw [key]; linarith
  exact pos_of_mul_pos_right this hW.le

/-- An instance of `z61_core` (`G11 = G22 = 1`, `G02 = G12 = 0`, `p = 3/10`, `q = 1/5`, `r = 1`, `D = 1`, `W = 2`). -/
example : (0 : ℝ) < 3/10 * 0 + (1/5 - 1) * 0 + 1 * 1 :=
  z61_core (G11 := 1) (G22 := 1) (G02 := 0) (G12 := 0) (p := 3/10) (q := 1/5) (r := 1) (D := 1) (W := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **`z5 < z3` at `b`** (pure): `⟪x3 - x5, x3 - x2⟫ > 0` from `h7`, `n8row`, `hole4` with multipliers
`l1, l2, l4 ≥ 0`, when the residual coefficients `c00 > 0`, `c11, c22, c01, c02 ≥ 0` (LP certificate; the residual
is `c00 G00 + c11 G11 + c22 G22 + c01 (-G01) + c02 (-G02)`). -/
theorem z53_core {G00 G11 G22 G01 G02 G12 p q r d e f o3 D W l1 l2 l4 : ℝ}
    (hG00 : 0 < G00) (hG11 : 0 ≤ G11) (hG22 : 0 ≤ G22) (h01 : G01 ≤ 0) (h02 : G02 ≤ 0) (htie : G02 = G12)
    (h7 : G00 - G02 < o3 * (G22 - G02)) (hn8 : D * (G11 - G12) < W * (G22 - G12))
    (hole4 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * -G01 - ((d - 1) * o3 + f) * -G02 - e * o3 * -G12)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl4 : 0 ≤ l4)
    (c00 : 0 < p * (p - d) + l1 + l4 * (1 - d))
    (c11 : 0 ≤ (q - e) * (q - 1) + l2 * D)
    (c22 : 0 ≤ r * (r - f) - l1 * o3 - l2 * W - l4 * f * o3)
    (c01 : 0 ≤ l4 * e - ((p - d) * (q - 1) + (q - e) * p))
    (c02 : 0 ≤ -((p - d) * r + (r - f) * p + (q - e) * r + (r - f) * (q - 1)) + l1 * (1 - o3) + l2 * (D - W) +
      l4 * ((d - 1) * o3 + f + e * o3)) :
    0 < (p - d) * p * G00 + ((p - d) * (q - 1) + (q - e) * p) * G01 + (q - e) * (q - 1) * G11 +
      ((p - d) * r + (r - f) * p) * G02 + ((q - e) * r + (r - f) * (q - 1)) * G12 + (r - f) * r * G22 := by
  subst htie
  have key : (p - d) * p * G00 + ((p - d) * (q - 1) + (q - e) * p) * G01 + (q - e) * (q - 1) * G11 +
      ((p - d) * r + (r - f) * p) * G02 + ((q - e) * r + (r - f) * (q - 1)) * G02 + (r - f) * r * G22 =
      l1 * (o3 * (G22 - G02) - (G00 - G02)) + l2 * (W * (G22 - G02) - D * (G11 - G02)) +
      l4 * ((d - 1) * G00 + f * o3 * G22 - e * -G01 - ((d - 1) * o3 + f) * -G02 - e * o3 * -G02) +
      (p * (p - d) + l1 + l4 * (1 - d)) * G00 + ((q - e) * (q - 1) + l2 * D) * G11 +
      (r * (r - f) - l1 * o3 - l2 * W - l4 * f * o3) * G22 +
      (l4 * e - ((p - d) * (q - 1) + (q - e) * p)) * (-G01) +
      (-((p - d) * r + (r - f) * p + (q - e) * r + (r - f) * (q - 1)) + l1 * (1 - o3) + l2 * (D - W) +
        l4 * ((d - 1) * o3 + f + e * o3)) * (-G02) := by ring
  rw [key]
  have t1 : 0 ≤ l1 * (o3 * (G22 - G02) - (G00 - G02)) := mul_nonneg hl1 (by linarith)
  have t2 : 0 ≤ l2 * (W * (G22 - G02) - D * (G11 - G02)) := mul_nonneg hl2 (by linarith)
  have t3 := mul_nonneg hl4 hole4
  have t4 := mul_pos c00 hG00
  have t5 := mul_nonneg c11 hG11
  have t6 := mul_nonneg c22 hG22
  have t7 := mul_nonneg c01 (neg_nonneg.2 h01)
  have t8 := mul_nonneg c02 (neg_nonneg.2 h02)
  linarith

/-- An instance of `z53_core` (`G` = identity, `p = r = 1`, `q = d = f = 1/2`, `e = 2`, `ω3 = 2`, `D = 1`, `W = 2`,
`l = 0`). -/
example : (0 : ℝ) < (1 - 1/2) * 1 * 1 + ((1 - 1/2) * (1/2 - 1) + (1/2 - 2) * 1) * 0 + (1/2 - 2) * (1/2 - 1) * 1 +
    ((1 - 1/2) * 1 + (1 - 1/2) * 1) * 0 + ((1/2 - 2) * 1 + (1 - 1/2) * (1/2 - 1)) * 0 + (1 - 1/2) * 1 * 1 :=
  z53_core (G00 := 1) (G11 := 1) (G22 := 1) (G01 := 0) (G02 := 0) (G12 := 0) (p := 1) (q := 1/2) (r := 1)
    (d := 1/2) (e := 2) (f := 1/2) (o3 := 2) (D := 1) (W := 2) (l1 := 0) (l2 := 0) (l4 := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ## The named shape signs -/

/-- Shape signs of the two depth certificates (`p q r = X(3)`, `a b c = X(4)`, `d e f = X(5)`, `o3 = ω3`,
`D = a q - b p`, `W = p (1 - c) - a (1 - r)`): `S2` for `z1 < z6`, and an LP certificate `(l1, l2, l4)` for
`z5 < z3`.  SAMPLED (exact BigRat, w727/u36t/shape.cc): both hold on all 159 distinct exact slice points of
w727/s6cov/all.txt (min `S2` slack 0.0224, max `c00` at least 0.1229). -/
def ShapeU36 (p q r a b c d e f o3 : ℝ) : Prop :=
  (p * (1 - c) - a * (1 - r)) * (p + q + r - 1) ≤ r * (a * q - b * p) ∧
  ∃ l1 l2 l4 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l4 ∧
    0 < p * (p - d) + l1 + l4 * (1 - d) ∧
    0 ≤ (q - e) * (q - 1) + l2 * (a * q - b * p) ∧
    0 ≤ r * (r - f) - l1 * o3 - l2 * (p * (1 - c) - a * (1 - r)) - l4 * f * o3 ∧
    0 ≤ l4 * e - ((p - d) * (q - 1) + (q - e) * p) ∧
    0 ≤ -((p - d) * r + (r - f) * p + (q - e) * r + (r - f) * (q - 1)) + l1 * (1 - o3) +
      l2 * ((a * q - b * p) - (p * (1 - c) - a * (1 - r))) + l4 * ((d - 1) * o3 + f + e * o3)

/-- The shape signs at `x`. SAMPLED (named hypothesis). -/
def U36Shape (x : Fin 7 → ℝ³) : Prop :=
  ShapeU36 (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5) (oblX2 x 5)
    (oblX6 x 5) (omega3 x)

/-! ## Bridges -/

/-- `n8row` at `x` from R16's `⟪N8, V126⟫ < 0`. -/
theorem n8row (F : S0xFac 9 s0x_S24 x) (h8 : ⟪F.N 8, FootView126.V126 x⟫ < 0) :
    (oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) <
      (oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3)) *
        (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) :=
  n8row_core (neg_pos.2 (F.neg 8 1 (by decide))) (A585.aqbp_pos F) (A585.nk_id F) (A585.r16_frame F h8)

/-- **`z1 < z6` at `b = x3 - x2`** on the R16 tie. -/
theorem z16_b (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫) (h8 : ⟪F.N 8, FootView126.V126 x⟫ < 0)
    (hS : U36Shape x) : ⟪x 1, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ := by
  have T := T24.M4.type24OfFac F
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have h3 := Minimality.Cell2LC.hrep x F 3
  set e0 := x 0 - x 1; set e2 := x 2 - x 1; set e6 := x 6 - x 1
  have eb : x 3 - x 2 = oblX0 x 3 • e0 + (oblX2 x 3 - 1) • e2 + oblX6 x 3 • e6 := by
    rw [show x 3 - x 2 = (x 3 - x 1) - e2 by simp only [e2]; abel, h3]; module
  have key := z61_core hr (A585.aqbp_pos F) real_inner_self_nonneg real_inner_self_nonneg hO.2.1 htie
    (n8row F h8) hS.1
  have e : ⟪e6, x 3 - x 2⟫ = oblX0 x 3 * ⟪e0, e6⟫ + (oblX2 x 3 - 1) * ⟪e2, e6⟫ + oblX6 x 3 * ⟪e6, e6⟫ := by
    rw [eb]
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm e0 e6, real_inner_comm e2 e6]
  have : ⟪x 6 - x 1, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫ - ⟪x 1, x 3 - x 2⟫ := inner_sub_left _ _ _
  linarith

/-- **`z5 < z3` at `b = x3 - x2`** on the R16 tie (`h7`, `hole4`, `n8row`, `U36Shape`). -/
theorem z53_b (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫) (h8 : ⟪F.N 8, FootView126.V126 x⟫ < 0)
    (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x) (hS : U36Shape x) :
    ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
  obtain ⟨-, hG00, hG11, hG22, h01, h02⟩ := A585.slice_data F hO
  obtain ⟨-, l1, l2, l4, hl1, hl2, hl4, c00, c11, c22, c01, c02⟩ := hS
  have hV : Cell2LC.Vv x = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [Cell2LC.Vv, show x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) by abel, inner_sub_right]
  have hU : Cell2LC.Uu x = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [Cell2LC.Uu, show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel, inner_sub_right,
      real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  have hv7 : ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ <
      omega3 x * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) := by
    rw [hV, hU] at h7; linarith
  have h3 := Minimality.Cell2LC.hrep x F 3
  have h5 := Minimality.Cell2LC.hrep x F 5
  set e0 := x 0 - x 1; set e2 := x 2 - x 1; set e6 := x 6 - x 1
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set d := oblX0 x 5; set e := oblX2 x 5; set f := oblX6 x 5
  have eb : x 3 - x 2 = p • e0 + (q - 1) • e2 + r • e6 := by
    rw [show x 3 - x 2 = (x 3 - x 1) - e2 by simp only [e2]; abel, h3]; module
  have e35 : x 3 - x 5 = (p - d) • e0 + (q - e) • e2 + (r - f) • e6 := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, h3, h5]; module
  have key := z53_core (p := p) (q := q) (r := r) (d := d) (e := e) (f := f) hG00 hG11 hG22 h01 h02 htie hv7
    (n8row F h8) (A585.hole5_frame F hR) hl1 hl2 hl4 c00 c11 c22 c01 c02
  have ip : ⟪x 3 - x 5, x 3 - x 2⟫ = (p - d) * p * ⟪e0, e0⟫ + ((p - d) * (q - 1) + (q - e) * p) * ⟪e0, e2⟫ +
      (q - e) * (q - 1) * ⟪e2, e2⟫ + ((p - d) * r + (r - f) * p) * ⟪e0, e6⟫ +
      ((q - e) * r + (r - f) * (q - 1)) * ⟪e2, e6⟫ + (r - f) * r * ⟪e6, e6⟫ := by
    rw [e35, eb]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e0 e2, real_inner_comm e0 e6, real_inner_comm e2 e6]
    ring
  have : ⟪x 3 - x 5, x 3 - x 2⟫ = ⟪x 3, x 3 - x 2⟫ - ⟪x 5, x 3 - x 2⟫ := inner_sub_left _ _ _
  linarith

/-! ## The slice closer -/

/-- **`slice_u36`**: on the R16 tie (`OB1`, `HoleRows`, `⟪N8, V126⟫ < 0`, `h7`, `q ≤ 1`), the shape signs
`U36Shape` and the one named row `z0 < z5` at `b = x3 - x2` give `LexAny` (edge-23 view = `m.view.u36`).
The row `z0 < z5` is NOT implied by the linear slice rows (LP, w727/u36t/lp.cc) and fails at 2 of the 159 exact
slice points (exactly the 2 points `m.view.u36` misses). -/
theorem slice_u36 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫) (h8 : ⟪F.N 8, FootView126.V126 x⟫ < 0)
    (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x) (hq : oblX2 x 3 ≤ 1) (hS : U36Shape x)
    (h05 : 0 < ⟪x 5 - x 0, x 3 - x 2⟫) : Gen.LexAny F := by
  rw [inner_sub_left] at h05
  exact e23_lexAny F hq (by linarith) (z53_b F hO hR htie h8 h7 hS) (z16_b F hO htie h8 hS)

/-- **`sig6neg_rupert5`**: `A589.sig6neg_rupert4` with `hsplit` widened by the edge-23 row `z0 < z5` at
`x3 - x2` (under `U36Shape`). -/
theorem sig6neg_rupert5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hpr : 1 ≤ TailK2Close.Yf x 3 0 + TailK2Close.Yf x 3 2)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hS : A585.A585Shape x) (hS' : U36Shape x)
    (hsplit : AxM.LC016Rows F ∨ 0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∨ A589.L235Rows F ∨ A589.L235Rows5 F ∨
      0 < ⟪x 5 - x 0, x 3 - x 2⟫) :
    Gen.LexAny F ∨ Gen.SplitAny F ∨ LCTriAny F := by
  rcases hsplit with h | h | h | h | h05
  · exact A589.sig6neg_rupert4 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS (Or.inl h)
  · exact A589.sig6neg_rupert4 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS (Or.inr (Or.inl h))
  · exact A589.sig6neg_rupert4 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS
      (Or.inr (Or.inr (Or.inl h)))
  · exact A589.sig6neg_rupert4 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS
      (Or.inr (Or.inr (Or.inr h)))
  · have hq' : oblX2 x 3 ≤ 1 := by rw [← (TailK1aClose.yf_obl F 3).2.1]; exact hq
    exact Or.inl (slice_u36 F hO hR htie hR16.2.2.2.2.1 h7 hq' hS' h05)

end Minimality.U36
