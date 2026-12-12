module

public import Minimality.OffBandT2Res8
public import Minimality.OffBandT2Edge06
public import Minimality.OffBandFreeRows
public import Minimality.OffBandDepths

@[expose] public section

/-!
# s662: the edge-06 view closes the X = 0 edge of T2 for `lam >= 1` (REPORT659)

Letters of `lexAny_of_e06` (lex view `(x6 - x0, x3 - x0, x4 - x0)`, `z_i = ⟪x i, x6 - x0⟫`):
* F235 (L659a, metric-free): `s (f6 x6 - f6 x0) = (t - 1)(f6 x0 - f6 x2)`;
* E3 (L659b, any metric): `q ⟪x2 - x3, x6 - x0⟫ = R1 + (q - 1)(z6 - z0)` (`z` at view `x6 - x3`);
* E2 (L659c, X = 0 + pins): `t W ⟪x1 - x2, x6 - x0⟫ = |α|²(f t + (d+f)(s-1)) + t lam (1 - d + (lam-1) f)|u|²`;
* h46: `⟪x6 - x4, x6 - x0⟫ = lam² |u|²`.
Merge `x0_close_all`: `lam < 1` by V1 (`nz_pos`), `lam >= 1` by edge-06.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.OffBandT2X0Close

/-! ## Abstract identities -/

section Abs

/-- (L659b, abstract) `a = x0 - x1`, `b = x2 - x1`, `c = x6 - x1`, `x3 - x1 = p a + q b + r c`. -/
theorem e06_E3_abs (a b c : ℝ³) (p q r : ℝ) :
    q * ⟪b - (p • a + q • b + r • c), c - a⟫ =
      ⟪a - c, p • a + (q + r - 1) • c⟫ + (q - 1) * ⟪c - a, c - (p • a + q • b + r • c)⟫ := by
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm a b, real_inner_comm a c,
    real_inner_comm b c]
  ring

/-- (L659c, abstract) `α = x4 - x0`, `β = x5 - x0`, `u = x5 - x2`; left vector `W (x1 - x2)`,
right vector `x6 - x0 = α - lam u`. -/
theorem e06_E2_abs {α β u : ℝ³} {s t lam d f : ℝ} (P1 : ⟪u, α⟫ = 0) (P2 : ⟪u, β⟫ = 0)
    (P3 : (s - 1) * ⟪α, α⟫ + t * ⟪α, β⟫ = 0) :
    t * ⟪f • α - (d + f) • β + (d + f - 1 - lam * f) • u, α - lam • u⟫ =
      ⟪α, α⟫ * (f * t + (d + f) * (s - 1)) + t * lam * (1 - d + (lam - 1) * f) * ⟪u, u⟫ := by
  have hαu : ⟪α, u⟫ = 0 := by rw [real_inner_comm]; exact P1
  have hβu : ⟪β, u⟫ = 0 := by rw [real_inner_comm]; exact P2
  have hBA : ⟪β, α⟫ = ⟪α, β⟫ := real_inner_comm _ _
  simp only [inner_add_left, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (-t * lam * f) * hαu + t * lam * (d + f) * hβu
    + t * (d + f - 1 - lam * f) * P1 - t * (d + f) * hBA - (d + f) * P3

end Abs

/-! ## Point-level letters -/

section Pts
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.OffBandT2Res8 Minimality.OffBandT2Edge06
variable {x : Fin 7 → ℝ³}

/-- (L659a) `F235`: facet 6 (235) is down along `x6 - x0` (metric-free; any `lam`). -/
theorem e06_f235_X0 (F : S0xFac 9 s0x_S24 x) {s t lam : ℝ} (hs : 0 < s) (ht : 1 < t)
    (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : F.f 6 (x 6) < F.f 6 (x 0) := by
  have z2 := F.zero 6 2 (by decide)
  have z3 := F.zero 6 3 (by decide)
  have z5 := F.zero 6 5 (by decide)
  have n0 := F.neg 6 0 (by decide)
  have k60 := F.hN 6 (x 6) (x 0)
  have k02 := F.hN 6 (x 0) (x 2)
  have k32 := F.hN 6 (x 3) (x 2)
  have k52 := F.hN 6 (x 5) (x 2)
  have E6 := congrArg (fun v => ⟪F.N 6, v⟫) h6
  have E3 := congrArg (fun v => ⟪F.N 6, v⟫) hx3
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at E6 E3 k60 k02 k32 k52
  have key : s * (⟪F.N 6, x 6⟫ - ⟪F.N 6, x 0⟫) = (t - 1) * (⟪F.N 6, x 0⟫ - ⟪F.N 6, x 2⟫) := by
    linear_combination -s * E6 - E3 - k32 + (t + s * lam) * k52 + z3 + (t + s * lam - 1) * z2
      - (t + s * lam) * z5
  have h02 : ⟪F.N 6, x 0⟫ - ⟪F.N 6, x 2⟫ < 0 := by linarith
  have hneg : s * (⟪F.N 6, x 6⟫ - ⟪F.N 6, x 0⟫) < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg (by linarith) h02
  have : ⟪F.N 6, x 6⟫ - ⟪F.N 6, x 0⟫ < 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_nonneg hs.le hc]
  linarith

/-- (L659c) the E2 identity at point level. -/
theorem e06_E2_X0 {s t lam d e f : ℝ} (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hP : X0Pins x) :
    t * (d + e + f - 1) * ⟪x 1 - x 2, x 6 - x 0⟫ =
      ⟪x 4 - x 0, x 4 - x 0⟫ * (f * t + (d + f) * (s - 1)) +
        t * lam * (1 - d + (lam - 1) * f) * ⟪x 5 - x 2, x 5 - x 2⟫ := by
  obtain ⟨P3, -⟩ := pins_abs hx3 hP
  have hv : (d + e + f - 1) • (x 1 - x 2) = f • (x 4 - x 0) - (d + f) • (x 5 - x 0) +
      (d + f - 1 - lam * f) • (x 5 - x 2) := by
    calc (d + e + f - 1) • (x 1 - x 2)
        = (d + e + f - 1) • (x 1 - x 0) - (d + e + f - 1) • ((x 5 - x 0) - (x 5 - x 2)) := by
          rw [← smul_sub]; congr 1; abel
      _ = _ := by rw [h1]; module
  have h60 : x 6 - x 0 = (x 4 - x 0) - lam • (x 5 - x 2) := by
    rw [← h6]; abel
  rw [mul_assoc t, ← real_inner_smul_left, hv, h60]
  exact e06_E2_abs hP.1 hP.2.1 P3

/-- h46 on the pinned family: `⟪x6 - x4, x6 - x0⟫ = lam² |u|²`. -/
theorem e06_h46_ident {lam : ℝ} (h6 : x 4 - x 6 = lam • (x 5 - x 2)) (hP : X0Pins x) :
    ⟪x 6 - x 4, x 6 - x 0⟫ = lam ^ 2 * ⟪x 5 - x 2, x 5 - x 2⟫ := by
  have e64 : x 6 - x 4 = (-lam) • (x 5 - x 2) := by
    rw [neg_smul, ← h6]; abel
  have h60 : x 6 - x 0 = (x 4 - x 0) - lam • (x 5 - x 2) := by
    rw [← h6]; abel
  rw [e64, h60, inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    hP.1]
  ring

/-- **Edge-06 on the pinned X = 0 family**, `lam >= 1`, `d <= 1`; `h32` (the E3 letter) as input. -/
theorem e06_pts (F : S0xFac 9 s0x_S24 x) {s t lam d e f : ℝ} (hs : 1 < s) (ht : 1 < t)
    (hl : 1 ≤ lam) (hd : 0 < d) (hd1 : d ≤ 1) (he : 1 < e) (hf : 0 < f)
    (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hP : X0Pins x)
    (h32 : ⟪x 3, x 6 - x 0⟫ < ⟪x 2, x 6 - x 0⟫) : Gen.LexAny F := by
  have n40 : x 4 ≠ x 0 := (fac_ne F 0 (i := 0) (j := 4) (by decide) (by decide)).symm
  have n52 : x 5 ≠ x 2 := (fac_ne F 5 (i := 2) (j := 5) (by decide) (by decide)).symm
  have hA : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 n40)
  have hU : 0 < ⟪x 5 - x 2, x 5 - x 2⟫ := real_inner_self_pos.2 (sub_ne_zero.2 n52)
  have hf6 := e06_f235_X0 F (by linarith) ht h6 hx3
  have h21 : ⟪x 2, x 6 - x 0⟫ < ⟪x 1, x 6 - x 0⟫ := by
    have hid := e06_E2_X0 h6 h1 hx3 hP
    have k1 : 0 < f * t := mul_pos hf (by linarith)
    have k2 : 0 < (d + f) * (s - 1) := mul_pos (by linarith) (by linarith)
    have hK : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ * (f * t + (d + f) * (s - 1)) :=
      mul_pos hA (by linarith)
    have hL : 0 ≤ t * lam * (1 - d + (lam - 1) * f) * ⟪x 5 - x 2, x 5 - x 2⟫ := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) ?_) hU.le
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ lam - 1) hf.le]
    have hc : 0 < t * (d + e + f - 1) := mul_pos (by linarith) (by linarith)
    have hpos : 0 < t * (d + e + f - 1) * ⟪x 1 - x 2, x 6 - x 0⟫ := by rw [hid]; linarith
    have := (pos_iff_pos_of_mul_pos hpos).1 hc
    rw [inner_sub_left] at this; linarith
  have h46 : ⟪x 4, x 6 - x 0⟫ < ⟪x 6, x 6 - x 0⟫ := by
    have hid := e06_h46_ident h6 hP
    have : 0 < ⟪x 6 - x 4, x 6 - x 0⟫ := by
      rw [hid]; exact mul_pos (by positivity) hU
    rw [inner_sub_left] at this; linarith
  exact lexAny_of_e06 F hf6 h21 h32 h46

end Pts

/-! ## The frame form of E3 and the bridge -/

section Bridge
open Finset Minimality Minimality.T24 Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit
  Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet
  Minimality.OffBandWlog Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner
  Minimality.Frame Minimality.H21 Minimality.T24.Stmt Minimality.TailWire
  Minimality.T24.ChamberAssembly Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly Minimality.TailMirror
  Minimality.OpenSeven Minimality.OffBandT2Free
  Minimality.OffBandT2Guards Minimality.OffBandT2Wire Minimality.OffBandFreeRows
open Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandT2Signs Minimality.T24.ResidueRows
  Minimality.OffBandT2Res5 Minimality.OffBandT2Res6 Minimality.T24.CollarA2S Minimality.SeamRoute3
  Minimality.RimCell Minimality.OffBandDepths Minimality.OffBandT2Res8 Minimality.T24.CollarI1

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- (L659b, frame form) `q ⟪x2 - x3, x6 - x0⟫ = R1 + (q - 1) ⟪x6 - x0, x6 - x3⟫`, any metric. -/
theorem e06_E3 (F : S0xFac 9 s0x_S24 x) (H : Facts (frameY x 1 0 2 6) s t) :
    frameY x 1 0 2 6 3 1 * ⟪x 2 - x 3, x 6 - x 0⟫ =
      pr (Gm x) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 6) (rho1 (frameY x 1 0 2 6)) +
        (frameY x 1 0 2 6 3 1 - 1) * ⟪x 6 - x 0, x 6 - x 3⟫ := by
  have hE := frameE_det_ne_of_fac F
  rw [inner_g x 1 0 2 6 hE 2 3 6 0, inner_g x 1 0 2 6 hE 6 0 6 3, pr_Gm_eq]
  simp only [ipG, Fin.sum_univ_three, rho1, H.hY0, H.hY2, H.hY6, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, frameGram_symm x 1 0 2 6 1 0, frameGram_symm x 1 0 2 6 2 0,
    frameGram_symm x 1 0 2 6 2 1]
  ring

/-- The E3 letter `z3 < z2` at view `x6 - x0`: from `b3 > 1`, `R1 >= 0` and `z0 < z6` at `x6 - x3`. -/
theorem e06_h32 (F : S0xFac 9 s0x_S24 x) (H : Facts (frameY x 1 0 2 6) s t)
    (hq : 1 < frameY x 1 0 2 6 3 1)
    (hR1 : 0 ≤ pr (Gm x) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 6) (rho1 (frameY x 1 0 2 6)))
    (h06 : ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) : ⟪x 3, x 6 - x 0⟫ < ⟪x 2, x 6 - x 0⟫ := by
  have hid := e06_E3 F H
  have h63 : 0 < ⟪x 6 - x 0, x 6 - x 3⟫ := by rw [inner_sub_left]; linarith
  have hpos : 0 < frameY x 1 0 2 6 3 1 * ⟪x 2 - x 3, x 6 - x 0⟫ := by
    rw [hid]; nlinarith [mul_pos (by linarith : (0 : ℝ) < frameY x 1 0 2 6 3 1 - 1) h63]
  have := (pos_iff_pos_of_mul_pos hpos).1 (by linarith)
  rw [inner_sub_left] at this; linarith

/-- **e06_close**: on the X = 0 data (`tauB = 0`, `sigma = 0`) with the pins, `¬ Q45HalfPred` and
`1 <= lam`, the edge-06 view gives `LexAny` (`R1 >= 0`, `z0 < z6` at `x6 - x3` as inputs). -/
theorem e06_close (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hσ : sigma542 F = 0) (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0) (hP : X0Pins x)
    (hn : ¬ T24.Q45HalfPred F)
    (hl : 1 ≤ frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 5 1 - 1))
    (hR1 : 0 ≤ pr (Gm x) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 6) (rho1 (frameY x 1 0 2 6)))
    (h06 : ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) : Gen.LexAny F := by
  obtain ⟨hs1, ht1, hl0, hd, he, hf, ha, hc, hv, h1⟩ := x0_data hdom hT hg' hσ hτ0
  have C := tailCtx_of hdom hT
  have hb : frameY x 1 0 2 6 4 1 =
      frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 5 1 - 1) * (frameY x 1 0 2 6 5 1 - 1) := by
    field_simp [(by linarith : (0 : ℝ) < frameY x 1 0 2 6 5 1 - 1).ne']
  have hd1 : frameY x 1 0 2 6 5 0 ≤ 1 := by
    rcases ad_le_of_notPred hdom ha hb hc hn with h | h
    · rw [ha] at h; nlinarith
    · exact h
  have h32 := e06_h32 F C.facts C.hq1 hR1 h06
  exact e06_pts F hs1 ht1 hl hd hd1 he hf hv h1 C.hx3 hP h32

/-- **x0_close_all** (merge): the Residual8 hypotheses with `tauB = 0`, `¬ Q45HalfPred` and `p ≠ a`
are contradictory: `lam < 1` by V1 (`N_z > 0` from `nz_pos`), `lam >= 1` by edge-06. -/
theorem x0_close_all (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x) (hLD : 0 ≤ LamD (Yf x))
    (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F) (hσ : sigma542 F = 0)
    (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0) (hn : ¬ T24.Q45HalfPred F)
    (hpa : frameY x 1 0 2 6 3 0 ≠ frameY x 1 0 2 6 4 0)
    (hNR : ¬ IsRupert (univ.image x)) : False := by
  have hP := x0Pins_of_rows hdom hT hL hLD hg' hst hσ hτ0 hpa hNR
  rcases offBand4 hdom hT hL hLD hg' with hR | ⟨h02, -, -, h06⟩
  · exact hNR hR
  obtain ⟨hs1, ht1, hl0, hd, he, hf, ha, hc, hv, h1⟩ := x0_data hdom hT hg' hσ hτ0
  rcases lt_or_ge (frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 5 1 - 1)) 1 with hl1 | hl1
  · apply x0_close x F s t hdom hT hg' hσ h02 hτ0 hNR hP
    have hb : frameY x 1 0 2 6 4 1 =
        frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 5 1 - 1) * (frameY x 1 0 2 6 5 1 - 1) := by
      field_simp [(by linarith : (0 : ℝ) < frameY x 1 0 2 6 5 1 - 1).ne']
    unfold NzY
    apply not_lt.2
    rcases ad_le_of_notPred hdom ha hb hc hn with h | h
    · exact (nz_pos hl0 hl1 he (Or.inl (by rw [← ha]; exact h))).le
    · exact (nz_pos hl0 hl1 he (Or.inr h)).le
  · rcases t2_rows hdom hT hL hLD hg' with hR | ⟨-, -, ⟨hR1, -, -, -⟩⟩
    · exact hNR hR
    exact hNR (T24.EM.isRupert_of_lexAny F (e06_close hdom hT hg' hσ hτ0 hP hn hl1 hR1 h06))

end Bridge

end Minimality.OffBandT2X0Close
