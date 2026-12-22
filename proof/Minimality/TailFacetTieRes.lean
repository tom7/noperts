module

public import Minimality.TailFacetTieZ
public import Minimality.OffBandShape
public import Minimality.SeamT1Closed
public import Minimality.HeadLeafR

@[expose] public section

/-!
# s704: the small residuals of `TailFacetTieW63Open''''` (REPORT699, L699a-e)

* `n7_pos_of_lamD` (L699a): `0 ≤ LamD` (ChamberRes24) forces `⟪N7, x4 - x0⟫ > 0` on `r = 1`
  (`t LamD = q B - b (p + q)`, `p ⟪N7, d⟫ = -f7(x1) B`).
* `z_corner` (L699b): on Z (`z0 = z2 = z4` at `w = x3 - x6`) with OB1 and `⟪N1, l7⟫ ≥ 0`:
  `Wexpr ≤ 0`, and `Wexpr ≥ 0` only at the OB1 corner `⟪N1, l7⟫ = g01 = g12 = 0`
  (Gram identities `wid1`, `wid2`).
* `z_tlt1` (L699c): on Z, `s ⟪d, l7⟫ ≤ (1 - t) ⟪x6 - x0, l7⟫` forces `c5 = 1` and `Wexpr = 0`
  (`(1-t) α - t (1-f) B = -c t (p (1-e-f) + q d)`, `|l7|² > 0`, `f ≤ r` of NoCellIneqs).
  The tie `c5 = 1, Wexpr = 0` is NOT closed and stays a disjunct.
* `e04_rim'` (L699d, L699e): `e04_rim` with the `a = 1` tie (`⟪N5, d⟫ = 0`, tie-break `⟪N5, x1 - x0⟫ > 0`) and the
  `t = 1` tie (`⟪N6, d⟫ = 0`, tie-breaks at levels 1, 2) allowed.
* `TailFacetTieW63Open6` (minimal), `TailFacetTieW63Open5` (spec form), `W63Open4_of6`, `W63Open4_of`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace
open Finset

namespace Minimality.TailFacetTieRes

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24 Minimality.Frame Minimality.TailFacetTieZ
  Minimality.T24.ViewCell Minimality.T24.ViewGen Minimality.TailFacetTieE04 Minimality.T24.M4

/-! ### Gram identities (any real inner product space) -/

section Gram
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `p W' = (p+q)² (c g12 + (a+b-1) g01) - p |u|² n1 + b (p+q) ⟪u, w⟫ - (p+q) ⟪d, w⟫` with `u = e1 - e0`,
`d = (a-1) e0 + b e1 + c e2`, `w = p e0 + q e1`, `W' = (p+q) ⟪u, d⟫ - (p (b+c) - q (a-1)) |u|²`,
`n1 = p c - q (a+b-1)`. -/
theorem wid1 (e0 e1 e2 : E) (a b c p q : ℝ) :
    p * ((p + q) * ⟪e1 - e0, (a - 1) • e0 + b • e1 + c • e2⟫
      - (p * (b + c) - q * (a - 1)) * ⟪e1 - e0, e1 - e0⟫) =
    (p + q) ^ 2 * (c * ⟪e1, e2⟫ + (a + b - 1) * ⟪e0, e1⟫)
      - p * ⟪e1 - e0, e1 - e0⟫ * (p * c - q * (a + b - 1))
      + b * (p + q) * ⟪e1 - e0, p • e0 + q • e1⟫
      - (p + q) * ⟪(a - 1) • e0 + b • e1 + c • e2, p • e0 + q • e1⟫ := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm e0 e1, real_inner_comm e0 e2,
    real_inner_comm e1 e2]
  ring

/-- `p W' = (p+q)² c g12 + (a+b-1) |w|² - p² c |u|² + (a p - a q + 2 b p - p + q) ⟪u, w⟫ - (p+q) ⟪d, w⟫`. -/
theorem wid2 (e0 e1 e2 : E) (a b c p q : ℝ) :
    p * ((p + q) * ⟪e1 - e0, (a - 1) • e0 + b • e1 + c • e2⟫
      - (p * (b + c) - q * (a - 1)) * ⟪e1 - e0, e1 - e0⟫) =
    (p + q) ^ 2 * c * ⟪e1, e2⟫ + (a + b - 1) * ⟪p • e0 + q • e1, p • e0 + q • e1⟫
      - p ^ 2 * c * ⟪e1 - e0, e1 - e0⟫
      + (a * p - a * q + 2 * b * p - p + q) * ⟪e1 - e0, p • e0 + q • e1⟫
      - (p + q) * ⟪(a - 1) • e0 + b • e1 + c • e2, p • e0 + q • e1⟫ := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm e0 e1, real_inner_comm e0 e2,
    real_inner_comm e1 e2]
  ring

end Gram

/-- Scalar core of L699b. -/
theorem z_corner_core {a b c p q U W2 g01 g12 n1 W' : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    (hU : 0 < U) (hW2 : 0 ≤ W2) (h01 : g01 ≤ 0) (h12 : g12 ≤ 0) (hn : 0 ≤ n1)
    (I1 : p * W' = (p + q) ^ 2 * (c * g12 + (a + b - 1) * g01) - p * U * n1)
    (I2 : p * W' = (p + q) ^ 2 * c * g12 + (a + b - 1) * W2 - p ^ 2 * c * U) :
    W' ≤ 0 ∧ (0 ≤ W' → n1 = 0 ∧ g01 = 0 ∧ g12 = 0) := by
  have hA : 0 < (p + q) ^ 2 := pow_pos (by linarith) 2
  have t12 : (p + q) ^ 2 * c * g12 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hA hc).le h12
  have tU : 0 < p ^ 2 * c * U := mul_pos (mul_pos (pow_pos hp 2) hc) hU
  rcases le_or_gt (a + b) 1 with hab | hab
  · have t2 : (a + b - 1) * W2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hW2
    have hneg : p * W' < 0 := by rw [I2]; linarith
    have hW' : W' < 0 := by nlinarith
    exact ⟨hW'.le, fun h => absurd h (not_le.2 hW')⟩
  · have t01 : (a + b - 1) * g01 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h01
    have tc : c * g12 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le h12
    have s1 : (p + q) ^ 2 * (c * g12 + (a + b - 1) * g01) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)
    have s2 : 0 ≤ p * U * n1 := mul_nonneg (mul_pos hp hU).le hn
    have hle : p * W' ≤ 0 := by rw [I1]; linarith
    have hW' : W' ≤ 0 := by nlinarith
    refine ⟨hW', fun h => ?_⟩
    have h0 : W' = 0 := le_antisymm hW' h
    rw [h0, mul_zero] at I1
    have e1 : p * U * n1 = 0 := by linarith
    have e2 : (p + q) ^ 2 * (c * g12 + (a + b - 1) * g01) = 0 := by linarith
    have e3 : c * g12 + (a + b - 1) * g01 = 0 := (mul_eq_zero.1 e2).resolve_left hA.ne'
    have hn0 : n1 = 0 := (mul_eq_zero.1 e1).resolve_left (mul_pos hp hU).ne'
    have g12z : c * g12 = 0 := by linarith
    have g01z : (a + b - 1) * g01 = 0 := by linarith
    exact ⟨hn0, (mul_eq_zero.1 g01z).resolve_left (sub_pos.2 hab).ne',
      (mul_eq_zero.1 g12z).resolve_left hc.ne'⟩

/-- Non-vacuity of `z_corner_core` (`a = b = 1`, `W2 = 1`, all else `1` or `0`). -/
example : ∃ a b c p q U W2 g01 g12 n1 W' : ℝ, 0 < p ∧ 0 < q ∧ 0 < c ∧ 0 < U ∧ 0 ≤ W2 ∧ g01 ≤ 0 ∧
    g12 ≤ 0 ∧ 0 ≤ n1 ∧ p * W' = (p + q) ^ 2 * (c * g12 + (a + b - 1) * g01) - p * U * n1 ∧
    p * W' = (p + q) ^ 2 * c * g12 + (a + b - 1) * W2 - p ^ 2 * c * U :=
  ⟨1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, by norm_num⟩

variable {x : Fin 7 → ℝ³}

/-- Vector form of the frame coordinates of any vertex. -/
theorem hx_frame (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = frameY x 1 0 2 6 v 0 • (x 0 - x 1) + frameY x 1 0 2 6 v 1 • (x 2 - x 1)
      + frameY x 1 0 2 6 v 2 • (x 6 - x 1) := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hE v
  ext i
  have hi := congrArg (fun z => z i) h4
  simp [Minimality.Frame.frameE, Minimality.RimCell.emb, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] at hi ⊢
  linarith

/-- Facet 7 in frame coordinates on `r = 1`: `p ⟪N7, u⟫ = -f7(x1) (p + q)`,
`p ⟪N7, d⟫ = -f7(x1) (p (b + c) - q (a - 1))`. -/
theorem n7_coords (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0) :
    frameY x 1 0 2 6 3 0 * ⟪F.N 7, x 2 - x 0⟫ =
        -F.f 7 (x 1) * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 1) ∧
    frameY x 1 0 2 6 3 0 * ⟪F.N 7, x 4 - x 0⟫ =
        -F.f 7 (x 1) * (frameY x 1 0 2 6 3 0 * (frameY x 1 0 2 6 4 1 + frameY x 1 0 2 6 4 2)
          - frameY x 1 0 2 6 3 1 * (frameY x 1 0 2 6 4 0 - 1)) := by
  have hr := Minimality.TailFacetTieIds.r_one F hs ht hq h0
  have aff := Minimality.FacetCell236.affine_f F hs ht hq 7
  have a73 := aff 3
  have a74 := aff 4
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide), hr] at a73
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at a74
  rw [F.inner_sub, F.inner_sub, F.zero 7 2 (by decide)]
  constructor
  · linear_combination a73
  · linear_combination frameY x 1 0 2 6 3 0 * a74 + (1 - frameY x 1 0 2 6 4 0) * a73

/-- **L699b `z_corner`** (contains `z_wexpr_le_of_n1`).  Stratum Z (`r = 1`, `z0 = z2 = z4` at `w = x3 - x6`),
OB1 and `⟪N1, l7⟫ ≥ 0`: `Wexpr = ⟪x2 - x0, l7⟫ ≤ 0`, and `Wexpr ≥ 0` forces the OB1 corner
`⟪N1, l7⟫ = 0`, `g01 = g12 = 0`. -/
theorem z_corner (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0)
    (hO : Minimality.H24K.SAT.OB1 x)
    (h02 : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫) (h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫)
    (hN1 : 0 ≤ ⟪F.N 1, l7 F⟫) :
    ⟪x 2 - x 0, l7 F⟫ ≤ 0 ∧ (0 ≤ ⟪x 2 - x 0, l7 F⟫ →
      ⟪F.N 1, l7 F⟫ = 0 ∧ ⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0) := by
  have T := type24OfFac F
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hq
  have hr := Minimality.TailFacetTieIds.r_one F hs ht hq h0
  obtain ⟨n7u, n7d⟩ := n7_coords F hs ht hq h0
  obtain ⟨g01n, -, g12n⟩ := hO
  have h3 := hx_frame F 3
  have h4 := hx_frame F 4
  rw [hr] at h3
  have a14 := Minimality.FacetCell236.affine_f F hs ht hq 1 4
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at a14
  have hN := fac_l7 F 1
  rw [F.zero 1 0 (by decide)] at hN
  have hWl := inner_l7 F (x 2 - x 0)
  have n7u' := n7u
  have n7d' := n7d
  rw [F.inner_sub] at n7u' n7d'
  have p30 := H.p30
  have p31 := H.p31
  have p42 := H.p42
  set p := frameY x 1 0 2 6 3 0 with hp
  set q := frameY x 1 0 2 6 3 1 with hq'
  set a := frameY x 1 0 2 6 4 0 with ha
  set b := frameY x 1 0 2 6 4 1 with hb
  set c := frameY x 1 0 2 6 4 2 with hc
  have hu : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have hd : x 4 - x 0 = (a - 1) • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1) := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, h4]; module
  have hw : x 3 - x 6 = p • (x 0 - x 1) + q • (x 2 - x 1) := by
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, h3]; module
  have huw : ⟪x 2 - x 0, x 3 - x 6⟫ = 0 := by rw [inner_sub_left, h02, sub_self]
  have hdw : ⟪x 4 - x 0, x 3 - x 6⟫ = 0 := by rw [inner_sub_left, h04, sub_self]
  have I1 := wid1 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) a b c p q
  have I2 := wid2 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) a b c p q
  rw [← hu, ← hd, ← hw, huw, hdw] at I1 I2
  have hm := F.neg 7 1 (by decide)
  have hpW : p * ⟪x 2 - x 0, l7 F⟫ = -F.f 7 (x 1) * ((p + q) * ⟪x 2 - x 0, x 4 - x 0⟫
      - (p * (b + c) - q * (a - 1)) * ⟪x 2 - x 0, x 2 - x 0⟫) := by
    rw [hWl]
    linear_combination ⟪x 2 - x 0, x 4 - x 0⟫ * n7u - ⟪x 2 - x 0, x 2 - x 0⟫ * n7d
  have hpN : p * ⟪F.N 1, l7 F⟫ = (F.f 7 (x 1) * F.f 1 (x 2)) * (p * c - q * (a + b - 1)) := by
    linear_combination p * hN + F.f 1 (x 4) * n7u' - F.f 1 (x 2) * n7d'
      + (-(F.f 7 (x 1)) * (p + q)) * a14
  have hU : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  have hW2 : 0 ≤ ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_nonneg
  have k1 : 0 < F.f 7 (x 1) * F.f 1 (x 2) := mul_pos_of_neg_of_neg hm (F.neg 1 2 (by decide))
  have hn1 : 0 ≤ p * c - q * (a + b - 1) := by
    have h1 : 0 ≤ p * ⟪F.N 1, l7 F⟫ := mul_nonneg p30.le hN1
    rw [hpN] at h1
    exact (mul_nonneg_iff_of_pos_left k1).1 h1
  have I1' : p * ((p + q) * ⟪x 2 - x 0, x 4 - x 0⟫
      - (p * (b + c) - q * (a - 1)) * ⟪x 2 - x 0, x 2 - x 0⟫) =
      (p + q) ^ 2 * (c * ⟪x 2 - x 1, x 6 - x 1⟫ + (a + b - 1) * ⟪x 0 - x 1, x 2 - x 1⟫)
        - p * ⟪x 2 - x 0, x 2 - x 0⟫ * (p * c - q * (a + b - 1)) := by linear_combination I1
  have I2' : p * ((p + q) * ⟪x 2 - x 0, x 4 - x 0⟫
      - (p * (b + c) - q * (a - 1)) * ⟪x 2 - x 0, x 2 - x 0⟫) =
      (p + q) ^ 2 * c * ⟪x 2 - x 1, x 6 - x 1⟫ + (a + b - 1) * ⟪x 3 - x 6, x 3 - x 6⟫
        - p ^ 2 * c * ⟪x 2 - x 0, x 2 - x 0⟫ := by linear_combination I2
  have core := z_corner_core p30 p31 p42 hU hW2 g01n g12n hn1 I1' I2'
  have hmp : 0 < -F.f 7 (x 1) := neg_pos.2 hm
  have hWle : ⟪x 2 - x 0, l7 F⟫ ≤ 0 := by
    by_contra hn
    push Not at hn
    have h1 : 0 < p * ⟪x 2 - x 0, l7 F⟫ := mul_pos p30 hn
    rw [hpW] at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hmp.le core.1]
  refine ⟨hWle, fun hW => ?_⟩
  have hW' : 0 ≤ (p + q) * ⟪x 2 - x 0, x 4 - x 0⟫
      - (p * (b + c) - q * (a - 1)) * ⟪x 2 - x 0, x 2 - x 0⟫ := by
    have h1 : 0 ≤ p * ⟪x 2 - x 0, l7 F⟫ := mul_nonneg p30.le hW
    rw [hpW] at h1
    exact (mul_nonneg_iff_of_pos_left hmp).1 h1
  obtain ⟨hn0, hg01, hg12⟩ := core.2 hW'
  refine ⟨?_, hg01, hg12⟩
  have h1 : p * ⟪F.N 1, l7 F⟫ = 0 := by rw [hpN, hn0, mul_zero]
  exact (mul_eq_zero.1 h1).resolve_left p30.ne'

/-- **L699c `z_tlt1`.**  Stratum Z with `⟪N7, d⟫ ≥ 0`, `Wexpr ≥ 0`, `¬ FacetCellF` and
`s ⟪d, l7⟫ ≤ (1 - t) ⟪x6 - x0, l7⟫` (`z5 ≥ z3` along `l7`): only the tie `c5 = 1`, `Wexpr = 0` remains
(`t < 1` is not needed).  Identity `(1-t) α - t (1-f) B = -c t (p (1 - e - f) + q d)` with `l236_5`. -/
theorem z_tlt1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0)
    (hno : ¬ Minimality.T24.Z0.FacetCellF F)
    (h02 : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫) (h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫)
    (h7 : 0 ≤ ⟪F.N 7, x 4 - x 0⟫) (hW : 0 ≤ ⟪x 2 - x 0, l7 F⟫)
    (hdep : s * ⟪x 4 - x 0, l7 F⟫ ≤ (1 - t) * ⟪x 6 - x 0, l7 F⟫) :
    frameY x 1 0 2 6 5 2 = 1 ∧ ⟪x 2 - x 0, l7 F⟫ = 0 := by
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hq
  have hr := Minimality.TailFacetTieIds.r_one F hs ht hq h0
  obtain ⟨e30, e31, e32⟩ := Minimality.TailFacetTieIds.frameCoords F hs ht hq
  rw [hr] at e32
  obtain ⟨n7u, n7d⟩ := n7_coords F hs ht hq h0
  -- `f ≤ r = 1`
  have hf1 : frameY x 1 0 2 6 5 2 ≤ 1 := by
    have hnc := Minimality.NoCell24.noCellIneqs_frameY F hs ht hq hno
    have hf := hnc.2.2.2.2.1
    have cc := Minimality.NoCell24.coords_of_facts H
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.r] at hf
    rw [← cc.2.2, hr] at hf
    exact hf
  -- `l236_5`: `p (1 - e - f) + q d > 0`
  have hm5 : 0 < frameY x 1 0 2 6 3 0 * (1 - frameY x 1 0 2 6 5 1 - frameY x 1 0 2 6 5 2)
      + frameY x 1 0 2 6 3 1 * frameY x 1 0 2 6 5 0 := by
    have h := H.d5
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6] at h
    rw [hr] at h
    linarith
  -- decomposition of `x6 - x0` paired with `l7`
  have hc3 := Minimality.TailTies.obl_eq_one_of_N0 F h0
  have E := decomp6 F hc3
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  obtain ⟨o30, o31, -⟩ := Minimality.HeadLeafR.eo hE 3
  obtain ⟨o40, o41, o42⟩ := Minimality.HeadLeafR.eo hE 4
  rw [← o30, ← o31, ← o40, ← o41, ← o42] at E
  have hwl : ⟪x 3, l7 F⟫ = ⟪x 6, l7 F⟫ := by
    have a : ⟪x 3 - x 6, x 4 - x 0⟫ = 0 := by
      rw [real_inner_comm, inner_sub_left, ← h04]; ring
    have b : ⟪x 3 - x 6, x 2 - x 0⟫ = 0 := by
      rw [real_inner_comm, inner_sub_left, ← h02]; ring
    have c : ⟪x 3 - x 6, l7 F⟫ = 0 := by rw [inner_l7, a, b]; ring
    rw [inner_sub_left] at c; linarith
  have El := congrArg (fun v => ⟪v, l7 F⟫) E
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at El
  -- `|l7|² > 0`
  have hl0 : l7 F ≠ 0 := by
    intro h
    have := n8_l7 F h7
    rw [h, inner_zero_right] at this
    exact lt_irrefl _ this
  have hLpos : 0 < ⟪l7 F, l7 F⟫ := real_inner_self_pos.mpr hl0
  have hl : l7 F = ⟪F.N 7, x 2 - x 0⟫ • (x 4 - x 0) - ⟪F.N 7, x 4 - x 0⟫ • (x 2 - x 0) := rfl
  have hLL := congrArg (fun v => ⟪v, l7 F⟫) hl
  simp only [inner_sub_left, real_inner_smul_left] at hLL
  have hDl := d_l7_pos F h7 hW
  rw [inner_sub_left] at hDl hW hdep
  rw [inner_sub_left] at hdep
  have hm := F.neg 7 1 (by decide)
  have p30 := H.p30
  have p31 := H.p31
  have p42 := H.p42
  set p := frameY x 1 0 2 6 3 0 with hp
  set q := frameY x 1 0 2 6 3 1 with hq'
  set a := frameY x 1 0 2 6 4 0 with ha
  set b := frameY x 1 0 2 6 4 1 with hb
  set c := frameY x 1 0 2 6 4 2 with hc
  set d := frameY x 1 0 2 6 5 0 with hd
  set e := frameY x 1 0 2 6 5 1 with he
  set f := frameY x 1 0 2 6 5 2 with hf
  set z0 := ⟪x 0, l7 F⟫
  set z2 := ⟪x 2, l7 F⟫
  set z4 := ⟪x 4, l7 F⟫
  set z6 := ⟪x 6, l7 F⟫
  -- `A D - B W > 0`
  have hAB : 0 < (p + q) * (z4 - z0) - (p * (b + c) - q * (a - 1)) * (z2 - z0) := by
    have h1 : p * ⟪l7 F, l7 F⟫ =
        -F.f 7 (x 1) * ((p + q) * (z4 - z0) - (p * (b + c) - q * (a - 1)) * (z2 - z0)) := by
      rw [hLL]; linear_combination (z4 - z0) * n7u - (z2 - z0) * n7d
    have h2 : 0 < -F.f 7 (x 1) * ((p + q) * (z4 - z0) - (p * (b + c) - q * (a - 1)) * (z2 - z0)) := by
      rw [← h1]; exact mul_pos p30 hLpos
    exact pos_of_mul_pos_right h2 (neg_pos.2 hm).le
  have hstar : (1 - t) * (q * (a + c - 1) - b * p) - t * (1 - f) * (p * (b + c) - q * (a - 1)) =
      -c * t * (p * (1 - e - f) + q * d) := by
    linear_combination (-c * q) * e30 + (c * p) * e31 + (a * q - b * p - q) * e32
  have key : c * (p + q) * ((1 - t) * (z6 - z0)) - c * (p + q) * (s * (z4 - z0)) =
      -c * t * (p * (1 - e - f) + q * d) * (z2 - z0)
        - t * (1 - f) * ((p + q) * (z4 - z0) - (p * (b + c) - q * (a - 1)) * (z2 - z0)) := by
    linear_combination (1 - t) * El - (1 - t) * (a + b + c - 1) * hwl + ((p + q) * (z4 - z0)) * e32
      + (z2 - z0) * hstar
  have hk : 0 ≤ c * (p + q) * ((1 - t) * (z6 - z0)) - c * (p + q) * (s * (z4 - z0)) :=
    sub_nonneg.2 (mul_le_mul_of_nonneg_left hdep (mul_pos p42 (add_pos p30 p31)).le)
  rw [key] at hk
  have t1 : 0 ≤ c * t * (p * (1 - e - f) + q * d) * (z2 - z0) :=
    mul_nonneg (mul_pos (mul_pos p42 ht) hm5).le hW
  have t2 : 0 ≤ t * (1 - f) * ((p + q) * (z4 - z0) - (p * (b + c) - q * (a - 1)) * (z2 - z0)) :=
    mul_nonneg (mul_nonneg ht.le (by linarith)) hAB.le
  have u1 : c * t * (p * (1 - e - f) + q * d) * (z2 - z0) = 0 := by linarith
  have u2 : t * (1 - f) * ((p + q) * (z4 - z0) - (p * (b + c) - q * (a - 1)) * (z2 - z0)) = 0 := by
    linarith
  refine ⟨?_, ?_⟩
  · have := (mul_eq_zero.1 u2).resolve_right hAB.ne'
    have := (mul_eq_zero.1 this).resolve_left ht.ne'
    linarith
  · have := (mul_eq_zero.1 u1).resolve_left (mul_pos (mul_pos p42 ht) hm5).ne'
    rw [inner_sub_left]; linarith

/-! ### L699d / L699e: `e04_rim` with the `a = 1` and `t = 1` ties -/

/-! ### The Z stratum -/

/-- On Z (`z0 = z2`), what `w_view_Z`, `l7_view_Z_gen`, `z_corner`, `z_tlt1` leave: `Wexpr ≥ 0` and either the
OB1 corner or the tie `t < 1`, `c5 = 1`, `Wexpr = 0` (with `z5 ≥ z3` along `l7`). -/
theorem zcase (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0)
    (hO : Minimality.H24K.SAT.OB1 x) (hno : ¬ Minimality.T24.Z0.FacetCellF F)
    (hnl : ¬ Gen.LexAny F)
    (hz : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫) (h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫)
    (h7 : 0 ≤ ⟪F.N 7, x 4 - x 0⟫) :
    0 ≤ ⟪x 2 - x 0, l7 F⟫ ∧
      ((⟪F.N 1, l7 F⟫ = 0 ∧ ⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0 ∧
          ⟪x 2 - x 0, l7 F⟫ = 0) ∨
        (t < 1 ∧ frameY x 1 0 2 6 5 2 = 1 ∧ ⟪x 2 - x 0, l7 F⟫ = 0 ∧
          s * ⟪x 4 - x 0, l7 F⟫ ≤ (1 - t) * ⟪x 6 - x 0, l7 F⟫)) := by
  have hc3 := Minimality.TailTies.obl_eq_one_of_N0 F h0
  have h16 := Minimality.TailFacetTieWeak.h16_of_ob1 F hO hc3
  have hW : 0 ≤ ⟪x 2 - x 0, l7 F⟫ := by
    by_contra hn; push Not at hn; exact hnl (w_view_Z F h0 h16 hz h7 hn)
  refine ⟨hW, ?_⟩
  by_cases hN1 : 0 ≤ ⟪F.N 1, l7 F⟫
  · obtain ⟨hle, hc⟩ := z_corner F hs ht hq h0 hO hz h04 hN1
    obtain ⟨a, b, c⟩ := hc hW
    exact Or.inl ⟨a, b, c, le_antisymm hle hW⟩
  · push Not at hN1
    by_cases ht1 : 1 ≤ t
    · exact absurd (l7_view_Z_gen F hs ht (Or.inl ht1) hq h0 h16 hz h04 h7 hW hN1) hnl
    by_cases hd : (1 - t) * ⟪x 6 - x 0, l7 F⟫ < s * ⟪x 4 - x 0, l7 F⟫
    · exact absurd (l7_view_Z_gen F hs ht (Or.inr hd) hq h0 h16 hz h04 h7 hW hN1) hnl
    push Not at ht1 hd
    obtain ⟨hf, hW0⟩ := z_tlt1 F hs ht hq h0 hno hz h04 h7 hW hd
    exact Or.inr ⟨ht1, hf, hW0, hd⟩

/-! ### The reduced Props -/

end Minimality.TailFacetTieRes
