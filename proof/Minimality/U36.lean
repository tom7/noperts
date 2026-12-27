module

public import MathlibSubset
public import Minimality.Cell2Up025
public import Minimality.G10Core3
public import Minimality.G13Corner6
public import Minimality.LCCell
public import Minimality.OffBandShape
public import Minimality.LamZeroRows
public import Minimality.TailLamPos
public import Minimality.PStarPivot36
public import Minimality.TailK2Close
public import Minimality.TailK2Wire
public import Minimality.TailLam2Neg
public import Minimality.HeadMirrorMid
public import Minimality.Type24CoverOB1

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
private theorem n1_lex (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) :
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
private theorem nEdge_lex (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h2 : 2 ∈ s0x_S24 t) (h3 : 3 ∈ s0x_S24 t)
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

/-! ## Bridges -/

/-! ## The slice closer -/

end Minimality.U36
