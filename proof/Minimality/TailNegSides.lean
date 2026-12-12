module

public import Minimality.TailCornerAP
public import Minimality.Type24CoverK836Cell
public import Minimality.NoCell24

/-!
# S593: tail lemmas I1neg and I2neg (negative-side hypothesis of `isRupert_of_closedCell_q4`)

`Y = frameY x 1 0 2 6 = Yf x`, `(p, q, r) = Y 3`, `(a, b, c) = Y 4`, `(d, e, f) = Y 5`.

* **I1neg** (cell `c0536`, `U = {1,2,6,7}`, `Dn = {3,4,8}`, `cI1 = ![0,5,3,6]`; the cycle fact `cyc_I1` and
  `inj_cI1` are those of `TailR0Cells`, `by decide`).  The closure point `r74 x` (the ray `r7|4 = 236 ∩ 046`) is
  `lam • (x6 - x0) + mu • (x0 - x4)`, `lam = p (b + c) - (a - 1) (q + r - 1)` (this is `L1p - L2p` of `NoCell24`),
  `mu = p + q + r - 1`.  `i1_neg`: on `TailCtx` it is in the closed cell and one rim form is `< 0`.
  Hypotheses used: `Facts`, `gdet < 0`, `q > 1`, `a + c > 1`, and `L2p <= L1p` (`not FacetCellF`).
  NOT used: `hE`, `hB` (equivalent to `gdet < 0`, `q > 1`), `hGo` (OB1), `cbar`.  The PD-only identity
  (`i1_hn_of_decomp`) needs no metric hypothesis at all.
* **I2neg** (cell `c0264`, `U = {2,3,7,8}`, `Dn = {0,4,5}`): `i2_cellLe_iff`: `E1 = x2 - x1` is in the closed cell iff
  `0 <= Dcls` and `0 <= Kc`; `i2_neg`: with OB1 (`hGo`) both rim forms `F02`, `F62` are `< 0`.

Satisfiability (exact, Fractions): all 204 shapes of `w582/all204.shapes` (R0 tail points, e.g. `s1_2882770`) satisfy
`Facts`, `gdet < 0`, `q > 1`, `a + c > 1`, `lam = L1p - L2p > 0`, `Dcls >= 0` and `Kc >= 0` (204 / 204 each).
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.TailNegSides

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.Q4Conic
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailR0Wedge Minimality.TailR0Cells Minimality.T24.Corner
  Minimality.CoverOB1.K836Cell

/-! ### 0. Sign helpers for `X * D = φ * P` -/

theorem sgn_nonneg {X D φ P : ℝ} (h : X * D = φ * P) (hφ : φ < 0)
    (hD : (0 < D ∧ P ≤ 0) ∨ (D < 0 ∧ 0 ≤ P)) : 0 ≤ X := by
  rcases hD with ⟨hD, hP⟩ | ⟨hD, hP⟩
  · by_contra hX; push Not at hX
    nlinarith [mul_nonneg (neg_nonneg.2 hφ.le) (neg_nonneg.2 hP), mul_pos (neg_pos.2 hX) hD]
  · by_contra hX; push Not at hX
    nlinarith [mul_nonneg (neg_nonneg.2 hφ.le) hP, mul_pos (neg_pos.2 hX) (neg_pos.2 hD)]

theorem sgn_nonpos {X D φ P : ℝ} (h : X * D = φ * P) (hφ : φ < 0)
    (hD : (0 < D ∧ 0 ≤ P) ∨ (D < 0 ∧ P ≤ 0)) : X ≤ 0 := by
  rcases hD with ⟨hD, hP⟩ | ⟨hD, hP⟩
  · by_contra hX; push Not at hX
    nlinarith [mul_nonneg (neg_nonneg.2 hφ.le) hP, mul_pos hX hD]
  · by_contra hX; push Not at hX
    nlinarith [mul_nonneg (neg_nonneg.2 hφ.le) (neg_nonneg.2 hP), mul_pos hX (neg_pos.2 hD)]

theorem sgn_pos {X D φ P : ℝ} (h : X * D = φ * P) (hφ : φ < 0)
    (hD : (0 < D ∧ P < 0) ∨ (D < 0 ∧ 0 < P)) : 0 < X := by
  rcases hD with ⟨hD, hP⟩ | ⟨hD, hP⟩
  · by_contra hX; push Not at hX
    nlinarith [mul_pos (neg_pos.2 hφ) (neg_pos.2 hP), mul_nonneg (neg_nonneg.2 hX) hD.le]
  · by_contra hX; push Not at hX
    nlinarith [mul_pos (neg_pos.2 hφ) hP, mul_nonneg (neg_nonneg.2 hX) (neg_nonneg.2 hD.le)]

theorem sgn_neg {X D φ P : ℝ} (h : X * D = φ * P) (hφ : φ < 0)
    (hD : (0 < D ∧ 0 < P) ∨ (D < 0 ∧ P < 0)) : X < 0 := by
  rcases hD with ⟨hD, hP⟩ | ⟨hD, hP⟩
  · by_contra hX; push Not at hX
    nlinarith [mul_pos (neg_pos.2 hφ) hP, mul_nonneg hX hD.le]
  · by_contra hX; push Not at hX
    nlinarith [mul_pos (neg_pos.2 hφ) (neg_pos.2 hP), mul_nonneg hX (neg_nonneg.2 hD.le)]

theorem sgn_zero {X D φ P : ℝ} (h : X * D = φ * P) (hD : D ≠ 0) (hP : P = 0) : X = 0 := by
  rw [hP, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_right hD

theorem sgn_iff {X D φ P : ℝ} (h : X * D = φ * P) (hφ : φ < 0) (hD : 0 < D) :
    0 ≤ X ↔ P ≤ 0 := by
  constructor
  · intro hX
    by_contra hP; push Not at hP
    nlinarith [mul_nonneg hX hD.le, mul_pos (neg_pos.2 hφ) hP]
  · intro hP
    exact sgn_nonneg h hφ (Or.inl ⟨hD, hP⟩)

/-! ### 1. I1: coefficients and the ray `r7|4` -/

noncomputable def lamY (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Y 3 0 * (Y 4 1 + Y 4 2) - (Y 4 0 - 1) * (Y 3 1 + Y 3 2 - 1)

noncomputable def muY (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 3 0 + Y 3 1 + Y 3 2 - 1

/-- `det (Y j2 - Y j1, Y j3 - Y j1, v)` for `v = lam (Y6 - Y0) + mu (Y0 - Y4)`. -/
noncomputable def PP (Y : Fin 7 → Fin 3 → ℝ) (j1 j2 j3 : Fin 7) : ℝ :=
  lamY Y * (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y 6 - Y 0]).det +
    muY Y * (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y 0 - Y 4]).det

/-- The closure point `r7|4` of the cell `c0536 U1267 D348` (ray `236 ∩ 046`). -/
noncomputable def r74 (x : Fin 7 → ℝ³) : ℝ³ :=
  lamY (Yf x) • (x 6 - x 0) + muY (Yf x) • (x 0 - x 4)

theorem inner_r74 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (j1 j2 j3 w : Fin 7)
    (hj1 : j1 ∈ s0x_S24 k) (hj2 : j2 ∈ s0x_S24 k) (hj3 : j3 ∈ s0x_S24 k) :
    ⟪F.N k, r74 x⟫ * (Matrix.of ![Yf x j2 - Yf x j1, Yf x j3 - Yf x j1, Yf x w - Yf x j1]).det =
      F.f k (x w) * PP (Yf x) j1 j2 j3 := by
  have hE := frameE_det_ne_of_fac F
  have h1 := facet_inner_det_eq F hE (Yf x) (fun _ => rfl) k j1 j2 j3 w 6 0 hj1 hj2 hj3
  have h2 := facet_inner_det_eq F hE (Yf x) (fun _ => rfl) k j1 j2 j3 w 0 4 hj1 hj2 hj3
  unfold r74 PP
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  linear_combination (lamY (Yf x)) * h1 + (muY (Yf x)) * h2

/-- `lam >= 0` from `not FacetCellF` (`L2p <= L1p` of `NoCell24`; `lam = L1p - L2p`). -/
theorem lam_nonneg {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : TailCtx x F s t) :
    0 ≤ lamY (Yf x) := by
  have hnc := Minimality.NoCell24.noCellIneqs_frameY F C.hs C.ht C.hx3 C.hnf
  have h : Minimality.NoCell24.L2p (Minimality.NoCell24.cfgY (Yf x) s t) ≤
      Minimality.NoCell24.L1p (Minimality.NoCell24.cfgY (Yf x) s t) := hnc.2.2.2.2.2.2.1
  have hc := Minimality.NoCell24.coords_of_facts C.facts
  simp only [Minimality.NoCell24.L1p, Minimality.NoCell24.L2p, Minimality.NoCell24.cfgY,
    Minimality.NoCell24.Cfg.p, Minimality.NoCell24.Cfg.q, Minimality.NoCell24.Cfg.r] at h
  have e1 : Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := hc.1
  have e2 : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := hc.2.1
  have e3 : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := hc.2.2
  unfold lamY
  rw [e1, e2, e3]
  nlinarith [h]

theorem mu_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1) :
    0 < muY Y := by
  unfold muY
  linarith [H.p30, H.p32]

theorem D016 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det = 1 := by
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6]
  norm_num

theorem D346 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 3]).det := by
  have h := H.e0
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply] at h ⊢
  linarith

theorem PP016_neg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1) :
    PP Y 0 1 6 < 0 := by
  have hmu := mu_pos H hq1
  have hb := H.p41
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [PP, lamY, muY, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY6]
  unfold muY at hmu
  nlinarith [mul_pos hb hmu]

theorem PP025_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) (hA4 : 1 < Y 4 0 + Y 4 2) :
    0 < PP Y 0 2 5 := by
  have hb := H.p41
  have c3 := H.c3
  have c6 := H.c6
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [PP, lamY, muY, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY2, hY6] at c3 c6 hg ⊢
  nlinarith [mul_pos hb (neg_pos.2 c3), mul_pos (neg_pos.2 c3) (sub_pos.2 hA4),
    mul_pos (neg_pos.2 c6) (neg_pos.2 hg)]

theorem PP045_nonneg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hlam : 0 ≤ lamY Y) : 0 ≤ PP Y 0 4 5 := by
  have a6 := H.a6
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [PP, lamY, muY, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY6] at a6 hlam ⊢
  nlinarith [mul_nonneg a6.le hlam]

theorem PP046_zero {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : PP Y 0 4 6 = 0 := by
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [PP, lamY, muY, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY6]
  ring

theorem PP235_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) : 0 < PP Y 2 3 5 := by
  have d5 := H.d5
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [PP, lamY, muY, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY2, hY6] at d5 hg ⊢
  nlinarith [mul_pos d5 (neg_pos.2 hg)]

theorem PP236_zero {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : PP Y 2 3 6 = 0 := by
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [PP, lamY, muY, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY2, hY6]
  ring

theorem PP346_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : 0 < PP Y 3 4 6 := by
  have e2 := H.e2
  have b3 := H.b3
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [PP, lamY, muY, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY2, hY6] at e2 b3 ⊢
  nlinarith [mul_pos e2 (neg_pos.2 b3)]

/-- The cone inequality: `s * lam - (1 - t) * mu = t * d5` (needs `x3 = x0 + s (x4 - x0) + t (x5 - x0)`). -/
theorem cone_id {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    s * lamY Y - (1 - t) * muY Y = t * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
  have hc := Minimality.NoCell24.coords_of_facts H
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [lamY, muY, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY2, hY6]
  rw [hc.1, hc.2.1, hc.2.2]
  ring

/-- All seven facet values at `r74 x`: closed cell, and `⟪N1, r74⟫ > 0`. -/
theorem r74_cellLe {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : TailCtx x F s t) :
    CellLe F U_I1 Dn_I1 (r74 x) ∧ 0 < ⟪F.N 1, r74 x⟫ := by
  have H := C.facts
  have hlam := lam_nonneg C
  have n1 : 0 < ⟪F.N 1, r74 x⟫ := by
    have k := inner_r74 F 1 0 1 6 2 (by decide) (by decide) (by decide)
    rw [D016 H] at k
    exact sgn_pos k (F.neg 1 2 (by decide))
      (Or.inl ⟨by norm_num, PP016_neg H C.hq1⟩)
  have n2 : 0 < ⟪F.N 2, r74 x⟫ := by
    have k := inner_r74 F 2 0 2 5 1 (by decide) (by decide) (by decide)
    exact sgn_pos k (F.neg 2 1 (by decide))
      (Or.inr ⟨H.c1, PP025_pos H C.hg C.hA4⟩)
  have n3 : ⟪F.N 3, r74 x⟫ ≤ 0 := by
    have k := inner_r74 F 3 0 4 5 1 (by decide) (by decide) (by decide)
    exact sgn_nonpos k (F.neg 3 1 (by decide)) (Or.inl ⟨H.a1, PP045_nonneg H hlam⟩)
  have n4 : ⟪F.N 4, r74 x⟫ = 0 := by
    have k := inner_r74 F 4 0 4 6 1 (by decide) (by decide) (by decide)
    exact sgn_zero k H.b1.ne (PP046_zero H)
  have n6 : 0 < ⟪F.N 6, r74 x⟫ := by
    have k := inner_r74 F 6 2 3 5 0 (by decide) (by decide) (by decide)
    have hD : (Matrix.of ![Yf x 3 - Yf x 2, Yf x 5 - Yf x 2, Yf x 0 - Yf x 2]).det < 0 := by
      have := H.f0; linarith
    exact sgn_pos k (F.neg 6 0 (by decide)) (Or.inr ⟨hD, PP235_pos H C.hg⟩)
  have n7 : ⟪F.N 7, r74 x⟫ = 0 := by
    have k := inner_r74 F 7 2 3 6 0 (by decide) (by decide) (by decide)
    exact sgn_zero k H.d0.ne' (PP236_zero H)
  have n8 : ⟪F.N 8, r74 x⟫ ≤ 0 := by
    have k := inner_r74 F 8 3 4 6 0 (by decide) (by decide) (by decide)
    exact sgn_nonpos k (F.neg 8 0 (by decide)) (Or.inl ⟨D346 H, (PP346_pos H).le⟩)
  refine ⟨⟨fun k hk => ?_, fun k hk => ?_⟩, n1⟩
  · simp only [U_I1, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact n1.le
    · exact n2.le
    · exact n6.le
    · exact n7.ge
  · simp only [Dn_I1, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact n3
    · exact n4.le
    · exact n8

/-! ### 2. I1: the PD-only identity (no inner-product hypothesis) -/

/-- If `u = l (x6 - x0) + m (x0 - x4)` with `l >= 0`, `m > 0`, `u ≠ 0`, and (`t <= 1` implies
`s l - (1 - t) m >= 0`), then one of the four rim forms `F05, F06, F35, F36` at `u` is `< 0`, for EVERY
inner product (the only input is `x3 = x0 + s (x4 - x0) + t (x5 - x0)`, `s, t > 0`). -/
theorem i1_hn_of_decomp {x : Fin 7 → ℝ³} {s t l m : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hl : 0 ≤ l) (hm : 0 < m) (hk : t ≤ 1 → 0 ≤ s * l - (1 - t) * m)
    (hu0 : l • (x 6 - x 0) + m • (x 0 - x 4) ≠ 0) :
    ∃ p ∈ diagPairs, ⟪x (cI1 p.1) - x (cI1 p.2), l • (x 6 - x 0) + m • (x 0 - x 4)⟫ < 0 := by
  set u : ℝ³ := l • (x 6 - x 0) + m • (x 0 - x 4) with hu
  by_contra H
  push Not at H
  have h01 := H (0, 1) (by decide)
  have h03 := H (0, 3) (by decide)
  have h21 := H (2, 1) (by decide)
  have h23 := H (2, 3) (by decide)
  simp only [cI1, Matrix.cons_val, inner_sub_left] at h01 h03 h21 h23
  have hN : 0 < ⟪u, u⟫ :=
    lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (fun h => hu0 (inner_self_eq_zero.1 h)))
  have hrel : ⟪x 3, u⟫ - ⟪x 0, u⟫ = s * (⟪x 4, u⟫ - ⟪x 0, u⟫) + t * (⟪x 5, u⟫ - ⟪x 0, u⟫) := by
    have := congrArg (fun v : ℝ³ => ⟪v, u⟫) hx3
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this
    exact this
  have hNe : ⟪u, u⟫ = l * (⟪x 6, u⟫ - ⟪x 0, u⟫) + m * (⟪x 0, u⟫ - ⟪x 4, u⟫) := by
    calc ⟪u, u⟫ = ⟪l • (x 6 - x 0) + m • (x 0 - x 4), u⟫ := by rw [← hu]
      _ = _ := by simp only [inner_add_left, real_inner_smul_left, inner_sub_left]
  rcases le_total 1 t with h1 | h2
  · have key : s * ⟪u, u⟫ = -(s * l) * (⟪x 0, u⟫ - ⟪x 6, u⟫) - m * (⟪x 3, u⟫ - ⟪x 5, u⟫)
        - m * (t - 1) * (⟪x 0, u⟫ - ⟪x 5, u⟫) := by
      rw [hNe]; linear_combination m * hrel
    nlinarith [mul_nonneg (mul_nonneg hs.le hl) h03, mul_nonneg hm.le h21,
      mul_nonneg (mul_nonneg hm.le (sub_nonneg.2 h1)) h01, mul_pos hs hN]
  · have hk' := hk h2
    have key : s * ⟪u, u⟫ = -(s * l - (1 - t) * m) * (⟪x 0, u⟫ - ⟪x 6, u⟫)
        - m * ((1 - t) * (⟪x 3, u⟫ - ⟪x 6, u⟫) + t * (⟪x 3, u⟫ - ⟪x 5, u⟫)) := by
      rw [hNe]; linear_combination m * hrel
    nlinarith [mul_nonneg hk' h03, mul_nonneg (mul_nonneg hm.le (sub_nonneg.2 h2)) h23,
      mul_nonneg (mul_nonneg hm.le ht.le) h21, mul_pos hs hN]

/-- **Lemma I1neg.**  On `TailCtx` the closure point `r74 x` of the cell `c0536 U1267 D348` lies in the closed cell
and one of the four rim forms `F05, F06, F35, F36` (pairs `(0,1), (0,3), (2,1), (2,3)` of `cI1`) is `< 0` there:
this is the negative-side hypotheses `hg`, `hn` of `isRupert_of_closedCell_q4` for `c = cI1`. -/
theorem i1_neg {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : TailCtx x F s t) :
    CellLe F U_I1 Dn_I1 (r74 x) ∧
      ∃ p ∈ diagPairs, ⟪x (cI1 p.1) - x (cI1 p.2), r74 x⟫ < 0 := by
  obtain ⟨hc, n1⟩ := r74_cellLe C
  refine ⟨hc, ?_⟩
  have hg0 : r74 x ≠ 0 := fun h => by rw [h, inner_zero_right] at n1; exact lt_irrefl _ n1
  refine i1_hn_of_decomp C.hs C.ht C.hx3 (lam_nonneg C) (mu_pos C.facts C.hq1) (fun _ => ?_) hg0
  rw [cone_id C.facts]
  exact (mul_pos C.ht C.facts.d5).le

/-! ### 3. I2: the edge view `E1 = x2 - x1` in the cell `c0264 U2378 D045` -/

noncomputable def Kc (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 4 2 * (1 - Y 5 0) - Y 5 2 * (1 - Y 4 0)

theorem inner_E1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (j1 j2 j3 w : Fin 7)
    (hj1 : j1 ∈ s0x_S24 k) (hj2 : j2 ∈ s0x_S24 k) (hj3 : j3 ∈ s0x_S24 k) :
    ⟪F.N k, x 2 - x 1⟫ * (Matrix.of ![Yf x j2 - Yf x j1, Yf x j3 - Yf x j1, Yf x w - Yf x j1]).det =
      F.f k (x w) *
        (Matrix.of ![Yf x j2 - Yf x j1, Yf x j3 - Yf x j1, Yf x 2 - Yf x 1]).det :=
  facet_inner_det_eq F (frameE_det_ne_of_fac F) (Yf x) (fun _ => rfl) k j1 j2 j3 w 2 1 hj1 hj2 hj3

theorem E1P {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 2 - Y 1]).det = Y 5 2 ∧
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 1]).det = -Kc Y ∧
    (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 1]).det = 1 - Y 4 0 - Y 4 2 ∧
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 2 - Y 1]).det = -Y 3 0 ∧
    (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 2 - Y 1]).det =
      -(Matrix.of ![Y 2 - Y 1, Y 4 - Y 6, Y 3 - Y 6]).det := by
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [Kc, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- `E1 = x2 - x1` is in the closed cell of `I2` iff `Dcls >= 0` and `Kc >= 0`
(`N2.E1 = f`, `N7.E1 = p`, `N4.E1 = 1 - a - c < 0` are automatic; `N0.E1 = N5.E1 = 0`). -/
theorem i2_cellLe_iff {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : TailCtx x F s t) :
    CellLe F U_I2 Dn_I2 (x 2 - x 1) ↔ 0 ≤ Dcls x ∧ 0 ≤ Kc (Yf x) := by
  have H := C.facts
  obtain ⟨e2, e3, e4, e7, e8⟩ := E1P H
  have n2 : 0 < ⟪F.N 2, x 2 - x 1⟫ := by
    have k := inner_E1 F 2 0 2 5 1 (by decide) (by decide) (by decide)
    rw [e2] at k
    exact sgn_pos k (F.neg 2 1 (by decide)) (Or.inr ⟨H.c1, H.p52⟩)
  have n7 : 0 < ⟪F.N 7, x 2 - x 1⟫ := by
    have k := inner_E1 F 7 2 3 6 0 (by decide) (by decide) (by decide)
    rw [e7] at k
    exact sgn_pos k (F.neg 7 0 (by decide)) (Or.inl ⟨H.d0, by linarith [H.p30]⟩)
  have n4 : ⟪F.N 4, x 2 - x 1⟫ < 0 := by
    have k := inner_E1 F 4 0 4 6 1 (by decide) (by decide) (by decide)
    rw [e4] at k
    exact sgn_neg k (F.neg 4 1 (by decide)) (Or.inr ⟨H.b1, by linarith [C.hA4]⟩)
  have n0 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_zero]
  have n5 : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_zero]
  have n3 : 0 ≤ ⟪F.N 3, x 2 - x 1⟫ ↔ 0 ≤ Kc (Yf x) := by
    have k := inner_E1 F 3 0 4 5 1 (by decide) (by decide) (by decide)
    rw [e3] at k
    rw [sgn_iff k (F.neg 3 1 (by decide)) H.a1]
    constructor <;> intro h <;> linarith
  have n8 : 0 ≤ ⟪F.N 8, x 2 - x 1⟫ ↔ 0 ≤ Dcls x := by
    have k := inner_E1 F 8 3 4 6 0 (by decide) (by decide) (by decide)
    rw [e8] at k
    rw [sgn_iff k (F.neg 8 0 (by decide)) (D346 H)]
    unfold Dcls
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨hU, -⟩
    exact ⟨n8.1 (hU 8 (by decide)), n3.1 (hU 3 (by decide))⟩
  · rintro ⟨hD, hK⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [U_I2, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact n2.le
      · exact n3.2 hK
      · exact n7.le
      · exact n8.2 hD
    · simp only [Dn_I2, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact n0.le
      · exact n4.le
      · exact n5.le

/-- OB1 rim forms at `E1`: `F02 = G01 - G11 < 0` and `F62 = G12 - G11 < 0` (any PD Gram with nonpositive
off-diagonal entries). -/
theorem i2_forms {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : TailCtx x F s t) :
    ⟪x 0 - x 2, x 2 - x 1⟫ < 0 ∧ ⟪x 6 - x 2, x 2 - x 1⟫ < 0 := by
  have hne : x 2 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => absurd (inj_of_fac24 F h) (by decide))
  have hpos : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
    lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (fun h => hne (inner_self_eq_zero.1 h)))
  have h01 := C.hGo 0 1 (by decide)
  have h21 := C.hGo 2 1 (by decide)
  simp only [Minimality.CoverOB1.frameGram, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h01 h21
  have e0 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have e6 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have a0 : ⟪x 0 - x 2, x 2 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫ := by
    rw [e0]; exact inner_sub_left (x 0 - x 1) (x 2 - x 1) (x 2 - x 1)
  have a6 : ⟪x 6 - x 2, x 2 - x 1⟫ = ⟪x 6 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫ := by
    rw [e6]; exact inner_sub_left (x 6 - x 1) (x 2 - x 1) (x 2 - x 1)
  rw [a0, a6]
  constructor <;> linarith

/-- **Lemma I2neg.**  If `Dcls >= 0` and `Kc >= 0`, `E1 = x2 - x1` is in the closed cell of `c0264 U2378 D045`
and both rim forms `F02`, `F62` (pairs `(0,1)`, `(2,1)` of `cI2`) are `< 0`: the negative-side hypotheses of
`isRupert_of_closedCell_q4` for `c = cI2`. -/
theorem i2_neg {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : TailCtx x F s t)
    (hD : 0 ≤ Dcls x) (hK : 0 ≤ Kc (Yf x)) :
    CellLe F U_I2 Dn_I2 (x 2 - x 1) ∧
      ∃ p ∈ diagPairs, ⟪x (cI2 p.1) - x (cI2 p.2), x 2 - x 1⟫ < 0 := by
  refine ⟨(i2_cellLe_iff C).2 ⟨hD, hK⟩, (0, 1), by decide, ?_⟩
  have := (i2_forms C).1
  simpa [cI2] using this

end Minimality.TailNegSides
