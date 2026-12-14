module

public import Minimality.G12CellCSplit

@[expose] public section

/-!
# G12CellCSmall: shrinking `G12CellC_split` (A405 `[C2-N2-POS]`, `[C2-CS-5RIM]`, `[THEOREM-LAM1-LT1]`)
-/

namespace Minimality.G12CellCSmall

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.G11bCells Minimality.G11bCells2 Minimality.G13Letter635 Minimality.G11bT3Letter
  Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.ChainTails13
  Minimality.G13Assembly2 Minimality.G13Corner7Proof Minimality.G12CellLetters Minimality.LongestEdge Minimality.TailR0Cells
open Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.T24.ChamberAssembly
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3 Minimality.ChainTails4
open Minimality.ChainTails5 Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8
open Minimality.ChainTails10 Minimality.ChainTails12
open Minimality.MuReciprocal Minimality.ChainTails9
open Minimality.RimBridge24

open Minimality.G12CellCSplit

/-! ### Frame decomposition -/

theorem frame_decC {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i : Fin 7) :
    x i - x 1 = Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
  have h := frame_eq x 1 0 2 6 hE i
  rw [emb_frameE_eq (x := x)] at h
  exact sub_eq_iff_eq_add'.2 h

theorem footVec_dec {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    footVec (x 3) (x 4) (x 6) =
      ((1 - footLam (x 3) (x 4) (x 6)) * Yf x 3 0 + footLam (x 3) (x 4) (x 6) * Yf x 4 0) • (x 0 - x 1) +
      ((1 - footLam (x 3) (x 4) (x 6)) * Yf x 3 1 + footLam (x 3) (x 4) (x 6) * Yf x 4 1) • (x 2 - x 1) +
      (((1 - footLam (x 3) (x 4) (x 6)) * Yf x 3 2 + footLam (x 3) (x 4) (x 6) * Yf x 4 2) - 1) •
        (x 6 - x 1) := by
  simp only [footVec]
  generalize footLam (x 3) (x 4) (x 6) = l
  have h36 : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) := by abel
  rw [h36, h46, frame_decC hE 3, frame_decC hE 4]
  module

theorem Nvec {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (u v w : ℝ) :
    ⟪F.N t, u • (x 0 - x 1) + v • (x 2 - x 1) + w • (x 6 - x 1)⟫ =
      u * (F.f t (x 0) - F.f t (x 1)) + v * (F.f t (x 2) - F.f t (x 1)) +
        w * (F.f t (x 6) - F.f t (x 1)) := by
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub]

theorem Nfr {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0) (t : Fin 9)
    (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) + Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
        Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  rw [← F.inner_sub, frame_decC hE i, Nvec]

/-! ### Real-number cores -/

/-- The Cauchy-Schwarz contradiction used three times. -/
theorem cs_core {u v g0 g1 p : ℝ} (hu : 0 < u) (hv : 0 < v) (hg0 : 0 < g0) (hg1 : 0 < g1)
    (hcs : p ^ 2 < g0 * g1) (h1 : u * g0 ≤ v * p) (h2 : v * g1 ≤ u * p) : False := by
  have hp1 : 0 ≤ v * g1 := by positivity
  have hp0 : 0 ≤ u * g0 := by positivity
  have := mul_le_mul h1 h2 hp1 (le_trans hp0 h1)
  nlinarith [mul_pos hu hv, mul_pos (mul_pos hu hv) (sub_pos.2 hcs)]

theorem key_i {u v w D κ d e f : ℝ} (hu : 0 < u) (hv : 0 < v) (hf : 0 < f) (hde : 1 < d + e)
    (hD : 0 < D) (hw : w ≤ 1) (hx : D = D * (d + e) + f * κ) :
    0 < u * D + v * D + (w - 1) * κ := by
  have h1 : f * (u * D + v * D + (w - 1) * κ) = D * (f * (u + v) + (1 - w) * (d + e - 1)) := by
    linear_combination (w - 1) * (-hx)
  have h2 : 0 < D * (f * (u + v) + (1 - w) * (d + e - 1)) := by
    have : 0 ≤ (1 - w) * (d + e - 1) := mul_nonneg (by linarith) (by linarith)
    positivity
  rw [← h1] at h2
  exact pos_of_mul_pos_right h2 hf.le

theorem conv_pos {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    0 < (1 - l) * a + l * b := by
  rcases h0.eq_or_lt with h | h
  · subst h; simpa using ha
  · nlinarith [mul_pos h hb, mul_nonneg (sub_nonneg.2 h1) ha.le]

/-! ### Gram facts -/

theorem gm00 (x : Fin 7 → ℝ³) : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, CoverOB1.frameGram]
theorem gm01 (x : Fin 7 → ℝ³) : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, CoverOB1.frameGram]
theorem gm10 (x : Fin 7 → ℝ³) : Gm x 1 0 = ⟪x 2 - x 1, x 0 - x 1⟫ := by simp [Gm, CoverOB1.frameGram]
theorem gm11 (x : Fin 7 → ℝ³) : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by simp [Gm, CoverOB1.frameGram]

/-- Strict Cauchy-Schwarz for `x 0 - x 1`, `x 2 - x 1` (they are independent). -/
theorem cs_strict {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ := by
  have hE := frameE_det_ne_of_fac F
  have hne : x 0 ≠ x 1 := (inj_of_fac24 F).ne (by decide)
  have g00 : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 hne)
  have hw : (![-⟪x 0 - x 1, x 2 - x 1⟫, ⟪x 0 - x 1, x 0 - x 1⟫, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this
    exact hne (sub_eq_zero.1 this)
  have hp := Gm_pd hE _ hw
  have hs : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, gm00, gm01, gm10, gm11, hs] at hp
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg g00.le (sub_nonneg.2 hc)]

/-! ### (i) `[C2-N2-POS]` -/

/-- `[C2-N2-POS]` (A405 1(a)): on `0 <= lam2 <= 1`, `0 <= N0.m2` forces `0 < N2.m2`.  Only the chamber
(positivity of `a3 b3 a4 b4 c5`, `d + e > 1`) is used; `BoxR2` is not needed. -/
theorem c2_n2_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hC : Chamber24 x s t)
    (h0 : 0 ≤ footLam (x 3) (x 4) (x 6)) (h1 : footLam (x 3) (x 4) (x 6) ≤ 1)
    (n0 : 0 ≤ ⟪F.N 0, footVec (x 3) (x 4) (x 6)⟫) : 0 < ⟪F.N 2, footVec (x 3) (x 4) (x 6)⟫ := by
  have hE := frameE_det_ne_of_fac F
  rw [footVec_dec hE, Nvec] at n0 ⊢
  have x5 := Nfr F hE 2 5
  generalize footLam (x 3) (x 4) (x 6) = l at *
  have z00 := F.zero 0 0 (by decide); have z01 := F.zero 0 1 (by decide); have z02 := F.zero 0 2 (by decide)
  have n06 := F.neg 0 6 (by decide)
  have z20 := F.zero 2 0 (by decide); have z22 := F.zero 2 2 (by decide); have z25 := F.zero 2 5 (by decide)
  have n21 := F.neg 2 1 (by decide); have n26 := F.neg 2 6 (by decide)
  have c := hC.cham
  have hw : (1 - l) * Yf x 3 2 + l * Yf x 4 2 ≤ 1 := by
    rw [z00, z01, z02] at n0
    by_contra hcon
    push Not at hcon
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hcon) n06]
  have hde : 1 < Yf x 5 0 + Yf x 5 1 := by
    have e5 := c.e5; have := mul_pos c.po5 c.pc5
    show 1 < frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1
    linarith
  rw [z20, z22]
  rw [z20, z22, z25] at x5
  have hu : 0 < (1 - l) * Yf x 3 0 + l * Yf x 4 0 := by
    exact conv_pos c.pa3 c.pa4 h0 h1
  have hv : 0 < (1 - l) * Yf x 3 1 + l * Yf x 4 1 := by
    exact conv_pos c.pb3 c.pb4 h0 h1
  have := key_i (u := (1 - l) * Yf x 3 0 + l * Yf x 4 0) (v := (1 - l) * Yf x 3 1 + l * Yf x 4 1)
    (w := (1 - l) * Yf x 3 2 + l * Yf x 4 2) (D := -F.f 2 (x 1)) (κ := F.f 2 (x 6) - F.f 2 (x 1))
    (d := Yf x 5 0) (e := Yf x 5 1) (f := Yf x 5 2) hu hv c.pc5 hde (by linarith) hw (by linarith)
  linarith

/-! ### (ii) `[C2-CS-5RIM]` -/

/-- `[C2-CS-5RIM]` (A405 1(b)): OB1, `0 <= lam2 <= 1`, `0 <= N0.m2` give `z1 < z0 or z1 < z2` at `m2`. -/
theorem c2_cs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hO : OB1 x) (hC : Chamber24 x s t)
    (h0 : 0 ≤ footLam (x 3) (x 4) (x 6)) (h1 : footLam (x 3) (x 4) (x 6) ≤ 1)
    (n0 : 0 ≤ ⟪F.N 0, footVec (x 3) (x 4) (x 6)⟫) :
    ⟪x 1, footVec (x 3) (x 4) (x 6)⟫ < ⟪x 0, footVec (x 3) (x 4) (x 6)⟫ ∨
      ⟪x 1, footVec (x 3) (x 4) (x 6)⟫ < ⟪x 2, footVec (x 3) (x 4) (x 6)⟫ := by
  have hE := frameE_det_ne_of_fac F
  obtain ⟨o01, o02, o12⟩ := hO
  have hcs := cs_strict F
  have g00 : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((inj_of_fac24 F).ne (by decide)))
  have g11 : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((inj_of_fac24 F).ne (by decide)))
  have hw0 : (1 - footLam (x 3) (x 4) (x 6)) * Yf x 3 2 + footLam (x 3) (x 4) (x 6) * Yf x 4 2 ≤ 1 := by
    have n0' := n0
    rw [footVec_dec hE, Nvec] at n0'
    generalize footLam (x 3) (x 4) (x 6) = l at *
    have z00 := F.zero 0 0 (by decide); have z01 := F.zero 0 1 (by decide); have z02 := F.zero 0 2 (by decide)
    have n06 := F.neg 0 6 (by decide)
    rw [z00, z01, z02] at n0'
    by_contra hcon
    push Not at hcon
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hcon) n06]
  by_contra hcon
  push Not at hcon
  have k0 : ⟪x 0 - x 1, footVec (x 3) (x 4) (x 6)⟫ ≤ 0 := by rw [inner_sub_left]; linarith [hcon.1]
  have k2 : ⟪x 2 - x 1, footVec (x 3) (x 4) (x 6)⟫ ≤ 0 := by rw [inner_sub_left]; linarith [hcon.2]
  rw [footVec_dec hE] at k0 k2
  generalize footLam (x 3) (x 4) (x 6) = l at *
  have c := hC.cham
  have hu : 0 < (1 - l) * Yf x 3 0 + l * Yf x 4 0 := conv_pos c.pa3 c.pa4 h0 h1
  have hv : 0 < (1 - l) * Yf x 3 1 + l * Yf x 4 1 := conv_pos c.pb3 c.pb4 h0 h1
  generalize (1 - l) * Yf x 3 0 + l * Yf x 4 0 = u at *
  generalize (1 - l) * Yf x 3 1 + l * Yf x 4 1 = v at *
  generalize (1 - l) * Yf x 3 2 + l * Yf x 4 2 = w at *
  have s10 : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _
  have s20 : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have s21 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  simp only [inner_add_right, real_inner_smul_right] at k0 k2
  refine cs_core (u := u) (v := v) (g0 := ⟪x 0 - x 1, x 0 - x 1⟫) (g1 := ⟪x 2 - x 1, x 2 - x 1⟫)
    (p := -⟪x 0 - x 1, x 2 - x 1⟫) hu hv g00 g11 (by nlinarith) ?_ ?_
  · nlinarith [mul_nonneg (sub_nonneg.2 hw0) (neg_nonneg.2 o02)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hw0) (neg_nonneg.2 o12)]

/-! ### (iii) `[THEOREM-LAM1-LT1]` -/

theorem ip_id (a b c : ℝ³) (u v w : ℝ) :
    ⟪(u • a + v • b + w • c) - c, b - c⟫ =
      u * ⟪a, b⟫ - u * ⟪a, c⟫ + v * ⟪b, b⟫ - v * ⟪b, c⟫ + (w - 1) * ⟪b, c⟫ - (w - 1) * ⟪c, c⟫ := by
  simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_comm b c]
  ring

theorem lam1_lt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hO : OB1 x) (hC : Chamber24 x s t)
    (hN7 : ⟪F.N 7, V012 x⟫ ≤ 0) (hw : Yf x 3 2 ≤ 1) : footLam (x 3) (x 6) (x 2) < 1 := by
  have hE := frameE_det_ne_of_fac F
  obtain ⟨o01, o02, o12⟩ := hO
  have hcs := cs_strict F
  have hinj := inj_of_fac24 F
  have g00 : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have g11 : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have g22 : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have c := hC.cham
  have hu : 0 < Yf x 3 0 := c.pa3
  have hv : 0 < Yf x 3 1 := c.pb3
  -- N7 box, rewritten
  have hV : ⟪F.N 7, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * (F.f 7 (x 0) - F.f 7 (x 1)) +
      (Gm x 0 0 - Gm x 0 1) * (F.f 7 (x 2) - F.f 7 (x 1)) := by
    rw [V012_eq]
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub]
  rw [hV, gm00, gm01, gm11] at hN7
  have x3 := Nfr F hE 7 3
  have z72 := F.zero 7 2 (by decide); have z73 := F.zero 7 3 (by decide); have z76 := F.zero 7 6 (by decide)
  have n71 := F.neg 7 1 (by decide)
  rw [z72] at hN7
  rw [z72, z73, z76] at x3
  -- u3 B <= k A
  have hB : Yf x 3 0 * (⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) ≤
      (Yf x 3 1 + Yf x 3 2 - 1) * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) := by
    set A := ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫
    set B := ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫
    set na := F.f 7 (x 0) - F.f 7 (x 1)
    have hk : 0 < -F.f 7 (x 1) := by linarith
    have h1 : Yf x 3 0 * (A * na + B * (0 - F.f 7 (x 1))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu.le (by linarith)
    have h2 : -F.f 7 (x 1) * (B * Yf x 3 0 - A * (Yf x 3 1 + Yf x 3 2 - 1)) =
        Yf x 3 0 * (A * na + B * (0 - F.f 7 (x 1))) := by
      linear_combination A * x3
    have h3 : -F.f 7 (x 1) * (B * Yf x 3 0 - A * (Yf x 3 1 + Yf x 3 2 - 1)) ≤ 0 := by rw [h2]; exact h1
    have h4 : B * Yf x 3 0 - A * (Yf x 3 1 + Yf x 3 2 - 1) ≤ 0 := by
      by_contra hcon; push Not at hcon; nlinarith [mul_pos hk hcon]
    linarith
  -- denominators and the identity
  have hd : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  unfold footLam
  rw [div_lt_one hd]
  have h36 : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
  have h32 : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
  have hid : ⟪x 3 - x 6, x 3 - x 6⟫ - ⟪x 3 - x 2, x 3 - x 6⟫ =
      Yf x 3 1 * ⟪x 2 - x 1, x 2 - x 1⟫ + Yf x 3 0 * ⟪x 0 - x 1, x 2 - x 1⟫ +
      Yf x 3 0 * (-⟪x 0 - x 1, x 6 - x 1⟫) + (1 - Yf x 3 2) * ⟪x 6 - x 1, x 6 - x 1⟫ +
      (-⟪x 2 - x 1, x 6 - x 1⟫) * (Yf x 3 1 + 1 - Yf x 3 2) := by
    have e : ⟪x 3 - x 6, x 3 - x 6⟫ - ⟪x 3 - x 2, x 3 - x 6⟫ = ⟪x 3 - x 6, (x 2 - x 1) - (x 6 - x 1)⟫ := by
      rw [← inner_sub_left, real_inner_comm]; congr 1; abel
    rw [e, h36, frame_decC hE 3, ip_id]
    ring
  have hkey : 0 < Yf x 3 1 * ⟪x 2 - x 1, x 2 - x 1⟫ + Yf x 3 0 * ⟪x 0 - x 1, x 2 - x 1⟫ := by
    by_contra hcon
    push Not at hcon
    refine cs_core (u := Yf x 3 0) (v := Yf x 3 1) (g0 := ⟪x 0 - x 1, x 0 - x 1⟫)
      (g1 := ⟪x 2 - x 1, x 2 - x 1⟫) (p := -⟪x 0 - x 1, x 2 - x 1⟫) hu hv g00 g11 (by nlinarith) ?_ ?_
    · have hA : 0 ≤ ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by linarith
      nlinarith [mul_nonneg (by linarith : 0 ≤ Yf x 3 1 - (Yf x 3 1 + Yf x 3 2 - 1)) hA]
    · linarith
  have h3 : 0 ≤ Yf x 3 0 * (-⟪x 0 - x 1, x 6 - x 1⟫) := mul_nonneg hu.le (by linarith)
  have h4 : 0 ≤ (1 - Yf x 3 2) * ⟪x 6 - x 1, x 6 - x 1⟫ := mul_nonneg (by linarith) g22.le
  have h5 : 0 ≤ (-⟪x 2 - x 1, x 6 - x 1⟫) * (Yf x 3 1 + 1 - Yf x 3 2) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-! ### The smaller C2 facts -/

/-- Cyclic unimodality of `(p, q, r, s) = (z4, z0, z1, z2)` from distinctness and the two non-alternation
conditions. -/
theorem cuni4_noalt {p q r s : ℝ} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hrs : r ≠ s) (h1 : r < q ∨ r < s) (h2 : s < p ∨ q < p) : IsCyclicUnimodal (cv4 p q r s) := by
  have hinj := cinj4 (z := cv4 p q r s) hpq hpr hps hqr hqs hrs
  have hc : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hmax : (q < p ∧ r < p ∧ s < p) ∨ (p < q ∧ r < q ∧ s < q) ∨ (p < r ∧ q < r ∧ s < r) ∨
      (p < s ∧ q < s ∧ r < s) := by
    rcases lt_or_gt_of_ne hpq with a | a <;> rcases lt_or_gt_of_ne hpr with b | b <;>
    rcases lt_or_gt_of_ne hps with c | c <;> rcases lt_or_gt_of_ne hqr with d | d <;>
    rcases lt_or_gt_of_ne hqs with e | e <;> rcases lt_or_gt_of_ne hrs with f | f <;>
    first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
  rcases hmax with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · refine isCyclicUnimodal_of_top (by norm_num) hinj 0 ?_
    intro i hi
    rcases hc i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact Or.inl a
    · exact h1
    · exact Or.inr c
  · refine isCyclicUnimodal_of_top (by norm_num) hinj 1 ?_
    intro i hi
    rcases hc i with rfl | rfl | rfl | rfl
    · exact Or.inr a
    · exact absurd rfl hi
    · exact Or.inl b
    · rcases h2 with h | h
      · exact Or.inr h
      · exact absurd h (not_lt.2 a.le)
  · exfalso
    rcases h1 with h | h <;> linarith
  · refine isCyclicUnimodal_of_top (by norm_num) hinj 3 ?_
    intro i hi
    rcases hc i with rfl | rfl | rfl | rfl
    · exact Or.inl a
    · rcases h2 with h | h
      · exact absurd h (not_lt.2 a.le)
      · exact Or.inl h
    · exact Or.inr c
    · exact absurd rfl hi

/-- The residual facts of letter C2, shrunk (A405): `0 < N2.m2` and the chain `z1 < z2 < z4 < z0` are replaced
by distinctness of `z4, z0, z1, z2` and `z2 < z4 or z0 < z4`. -/
def C2Facts' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 3) (x 4) (x 6) ∧ footLam (x 3) (x 4) (x 6) < 1 ∧
  0 < ⟪F.N 0, footVec (x 3) (x 4) (x 6)⟫ ∧ 0 < ⟪F.N 6, footVec (x 3) (x 4) (x 6)⟫ ∧
  ⟪x 4, footVec (x 3) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 3) (x 4) (x 6)⟫ ∧
  ⟪x 4, footVec (x 3) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 3) (x 4) (x 6)⟫ ∧
  ⟪x 4, footVec (x 3) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 3) (x 4) (x 6)⟫ ∧
  ⟪x 0, footVec (x 3) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 3) (x 4) (x 6)⟫ ∧
  ⟪x 0, footVec (x 3) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 3) (x 4) (x 6)⟫ ∧
  ⟪x 1, footVec (x 3) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 3) (x 4) (x 6)⟫ ∧
  (⟪x 2, footVec (x 3) (x 4) (x 6)⟫ < ⟪x 4, footVec (x 3) (x 4) (x 6)⟫ ∨
    ⟪x 0, footVec (x 3) (x 4) (x 6)⟫ < ⟪x 4, footVec (x 3) (x 4) (x 6)⟫)

theorem resC2_of_facts' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hO : OB1 x)
    (hC : Chamber24 x s t) (hf : C2Facts' x F) : ResC2 F := by
  obtain ⟨h0, h1, n0, n6, d40, d41, d42, d01, d02, d12, alt⟩ := hf
  have n2 := c2_n2_pos F hC h0.le h1.le n0.le
  have cs := c2_cs F hO hC h0.le h1.le n0.le
  unfold ResC2 CaseRes
  generalize footVec (x 3) (x 4) (x 6) = m at *
  refine ⟨h0, h1, {0, 2, 6}, by decide, by decide, ?_, ?_, ?_⟩
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact n0
    · exact n2
    · exact n6
  · intro t' ht' hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht' hn
    rcases ht' with rfl | rfl | rfl
    · exact absurd rfl hn.1
    · exact absurd rfl hn.2.1
    · exact absurd rfl hn.2.2
  · have hz : skipAt (fun i => ⟪x (rimC2_1 i), m⟫) 0 = cv4 ⟪x 4, m⟫ ⟪x 0, m⟫ ⟪x 1, m⟫ ⟪x 2, m⟫ := by
      funext j; fin_cases j <;> rfl
    rw [hz]
    exact cuni4_noalt d40 d41 d42 d01 d02 d12 cs alt

/-! ### The smaller split -/

/-- **Cell C, smaller split form.**  As `G12CellC_split`, with `C2Facts'` for the obtuse branch and the
acute branch needing `lam1 < 1` only when `w3 = Yf x 3 2 > 1` (for `w3 <= 1` it is `lam1_lt_one`). -/
def G12CellC_split' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → H3_num (x ∘ pi24) ≤ 0 →
    (0 < footLam (x 3) (x 6) (x 2) ∧ (1 < Yf x 3 2 → footLam (x 3) (x 6) (x 2) < 1) ∧ C1Facts x F) ∨
      C2Facts' x F

/-- The old split implies the smaller one (the new `C2Facts'` and `lam1 < 1` clause are weaker). -/
theorem split'_of_split (h : G12CellC_split) : G12CellC_split' := by
  intro x F s τ hG h1 h2 ho hH
  rcases h x F s τ hG h1 h2 ho hH with ⟨hl, hlt, hc⟩ | ⟨l0, l1, n0, n2, n6, z12, z24, z40⟩
  · exact Or.inl ⟨hl, fun _ => hlt, hc⟩
  · exact Or.inr ⟨l0, l1, n0, n6, z40.ne, (z12.trans z24).ne', z24.ne', (z12.trans (z24.trans z40)).ne',
      (z24.trans z40).ne', z12.ne, Or.inl z24⟩

/-- The smaller split suffices for cell C (it is weaker than `G12CellC_split`, so this is the useful
direction: `G12CellC_split'` is the Prop to prove). -/
theorem g12CellC_of_split' (h : G12CellC_split') : G12RemCellC := by
  intro x F s τ hG h1 h2 ho hH
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hG.1
  have hC := chamber24_of_hole hG.1
  rcases h x F s τ hG h1 h2 ho hH with ⟨hl, hlt, n1, n3, n4, z53, z30, z40⟩ | hc
  · have hlt' : footLam (x 3) (x 6) (x 2) < 1 := by
      by_cases hw : Yf x 3 2 ≤ 1
      · exact lam1_lt_one F hG.1.1 hC hG.2.2.1.2 hw
      · exact hlt (not_le.1 hw)
    exact rupert_of_resC1 (resC1_of_facts hs ht.le hC.hst hx3 hl hlt' n1 n3 n4 z53 z30 z40)
  · exact rupert_of_resC2 (resC2_of_facts' hG.1.1 hC hc)

end Minimality.G12CellCSmall
