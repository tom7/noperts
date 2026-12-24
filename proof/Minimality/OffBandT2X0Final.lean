module

public import Minimality.OffBandT2Res8
public import Minimality.OffBandT2X0Close
public import Minimality.OffBandT2Pa
public import Minimality.Type24ViewCell

@[expose] public section

/-!
# The X = 0 edge of T2 without `p ≠ a`, and its `Q45HalfPred` part by the view V5

(B) `x0Pins_of_rows'`: the pins without `hpa` (row P4 at `p = a` from `OffBandT2Pa.p4AtPa`);
`x0_close_all'` = `x0_close_all` without `hpa`.
(A) On `Q45HalfPred` (so `a, d > 1`), branches 2 / 3 (`z6 <= z2` at `x6 - x3`) are closed by the lex view
V5 = `(w0, x3 - x0, x0 - x4)`, `w0 = d (x5 - x0) + (1 - d)(x5 - x2)` (line of the planes 025 and 126 through
`x2`): up facets 235, 236, rim 2-5-3-6, `zeta5 = zeta3 < zeta6 < zeta2` (tie broken at level 1).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.OffBandT2X0Final

/-! ## (B) the pins without `p ≠ a` -/

section Pins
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
  Minimality.RimCell

open Finset Minimality Minimality.T24 Minimality.T24.TailCerts Minimality.TailSplit Minimality.TailK2Close
  Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.CoverOB1 Minimality.Frame Minimality.H21
  Minimality.T24.SAT Minimality.MidAssembly Minimality.OffBandT2Guards Minimality.OffBandT2Wire
  Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandDepths Minimality.OffBandT2Rows
  Minimality.OffBandT2Assemble Minimality.OffBandT2X0Pin Minimality.T24.CollarA2S Minimality.T24.CollarI1
  Minimality.T24.Sym Minimality.T24.ResidueRows

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
open Minimality.OffBandT2Res8

/-- **X0Pins from the rows, no `p ≠ a`**: row P4 at `p = a` is `OffBandT2Pa.p4AtPa`. -/
theorem x0Pins_of_rows' (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x)
    (hLD : 0 ≤ LamD (Yf x)) (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F)
    (hσ : sigma542 F = 0) (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0)
    (hNR : ¬ HasInwardMotion (univ.image x)) : X0Pins x := by
  obtain ⟨hs1, ht1, hl, hd, he, hf, ha, hc, -, -⟩ := x0_data hdom hT hg' hσ hτ0
  have C := tailCtx_of hdom hT
  have H := C.facts
  have hE := frameE_det_ne_of_fac F
  have hσB := sigB_of_sigma F H hσ
  have hN5 : 0 ≤ pr (Gm x) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4)
      (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2) :=
    row_of F hNR fun E hE' hn => n5_of_not_rupert H hs1 hσB (le_of_eq hτ0.symm) C.hA4 E hE' hn
  rcases t2_rows hdom hT hL hLD hg' with hR | hAD
  · exact absurd hR hNR
  have hgm0 := gm_of_mirror F C.facts hg'
  have hτ' := tau_of_T2 hdom hst hσ
  have hL2 : 0 ≤ pr (Gm x) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 5)
      ![frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 - 1, 0, frameY x 1 0 2 6 5 2] :=
    l2_of_T2 hdom hT hg' hst hσ (l2n_of C.facts hs1 hσB hτ' C.hA4 hgm0) hNR
  have hP4 : 0 ≤ pr (Gm x) (sigS6 (frameY x 1 0 2 6)) (rayS6 (frameY x 1 0 2 6)) :=
    OffBandT2Free.p4_T2_free hdom hT hg' hst hσ hNR OffBandT2Pa.p4AtPa
  obtain ⟨⟨hD1, -, -, hD4⟩, -, -⟩ := hAD
  have p0 := congrFun H.hx3 0
  have p1 := congrFun H.hx3 1
  have p2 := congrFun H.hx3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at p0 p1 p2
  simp at p0 p1 p2
  have e40 := inner_g x 1 0 2 6 hE 4 0 4 0
  have e45 := inner_g x 1 0 2 6 hE 4 0 5 0
  have e55 := inner_g x 1 0 2 6 hE 5 0 5 0
  have e524 := inner_g x 1 0 2 6 hE 5 2 4 0
  have e525 := inner_g x 1 0 2 6 hE 5 2 5 0
  rw [← pr_Gm_eq] at e40 e45 e55 e524 e525
  set Y := frameY x 1 0 2 6 with hY
  set lam := Y 4 1 / (Y 5 1 - 1) with hlam
  have hE1 : 0 < Y 5 1 - 1 := by linarith
  have hb : Y 4 1 = lam * (Y 5 1 - 1) := by rw [hlam]; field_simp
  have hp : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by linarith
  have hq : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by linarith
  have hr : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by linarith
  have hgpos : 0 < gam46 Y := by
    have : gam46 Y = lam * Y 5 2 * (t - 1) * (Y 5 0 + Y 5 1 + Y 5 2 - 1) := by
      unfold gam46; rw [hp, hq, hr, ha, hb, hc]; ring
    rw [this]
    exact mul_pos (mul_pos (mul_pos hl hf) (by linarith)) (by linarith)
  have hL8 : 0 ≤ pr (Gm x) (Y 3 - Y 4) ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0] := by
    exact l8_of_T2' hdom hT hg' hσ hgpos.le hNR
  have hs : ∀ i j, Gm x i j = Gm x j i := fun i j => by
    have := congrArg (fun M => M j i) (Gm_symm x)
    simpa [Matrix.transpose_apply] using this
  have hD1' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 1) (t2R9 (shY Y) 1) := by
    convert hD1 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY, H.hY0, H.hY6]
  have hD4' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 2) (t2R9 (shY Y) 2) := by
    convert hD4 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY, H.hY0, H.hY2]
  have hL2' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 4) (t2R9 (shY Y) 4) := by
    convert hL2 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY]
  have hL8' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 6) (t2R9 (shY Y) 6) := by
    convert hL8 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY]
  have hP4' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 7) (t2R9 (shY Y) 7) := by
    convert hP4 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY, sigS6, rayS6, H.hY2] <;> ring
  have hN5' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 8) (t2R9 (shY Y) 8) := by
    convert hN5 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY, H.hY0, H.hY2]
  have ha' : (shY Y).a = lam * (shY Y).d := by simp only [shY]; exact ha
  have hb' : (shY Y).b = lam * ((shY Y).e - 1) := by simp only [shY]; exact hb
  have hc' : (shY Y).c = 1 + lam * (shY Y).f := by simp only [shY]; exact hc
  have hp' : (shY Y).p = 1 + s * ((shY Y).a - 1) + t * ((shY Y).d - 1) := by simp only [shY]; exact hp
  have hq' : (shY Y).q = s * (shY Y).b + t * (shY Y).e := by simp only [shY]; exact hq
  have hr' : (shY Y).r = s * (shY Y).c + t * (shY Y).f := by simp only [shY]; exact hr
  obtain ⟨z1, z2, -, -, z7, z8⟩ := rows_zero_of_X0 hs (shY Y) lam s t hl (by simpa [shY] using hf)
    (by linarith) (by simpa [shY] using he) ha' hb' hc' hp' hq' hr' hD1' hD4' hL2' hL8' hP4' hN5'
  obtain ⟨i1, i2, i3, i4⟩ := pins_of_X0 hs (shY Y) lam s t (by linarith) ha' hb' hc' hp' hq' hr'
    z1 z2 z7 z8
  have vA : Y 4 - Y 0 = ![(shY Y).a - 1, (shY Y).b, (shY Y).c] := by
    funext k; fin_cases k <;> simp [shY, H.hY0]
  have vB : Y 5 - Y 0 = ![(shY Y).d - 1, (shY Y).e, (shY Y).f] := by
    funext k; fin_cases k <;> simp [shY, H.hY0]
  have vU : Y 5 - Y 2 = ![(shY Y).d, (shY Y).e - 1, (shY Y).f] := by
    funext k; fin_cases k <;> simp [shY, H.hY2]
  rw [vA] at e40 e45 e524
  rw [vB] at e45 e55 e525
  rw [vU] at e524 e525
  have e34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, C.hx3]; module
  have e35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, C.hx3]; module
  refine ⟨by rw [e524]; exact i1, by rw [e525]; exact i2, ?_, ?_⟩
  · rw [e34, inner_add_right, real_inner_smul_right, real_inner_smul_right, e40, e45]; exact i3
  · rw [e35, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, e45, e55]
    exact i4

end Pins

/-! ## (B') `x0_close_all` without `p ≠ a` -/

section Close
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
  Minimality.OffBandT2X0Close

/-- **x0_close_all'**: `x0_close_all` without `p ≠ a`. -/
private theorem x0_close_all' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x) (hLD : 0 ≤ LamD (Yf x))
    (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F) (hσ : sigma542 F = 0)
    (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0) (hn : ¬ T24.Q45HalfPred F)
    (hNR : ¬ HasInwardMotion (univ.image x)) : False := by
  have hP := x0Pins_of_rows' hdom hT hL hLD hg' hst hσ hτ0 hNR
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
    exact hNR (T24.EM.hasInwardMotion_of_lexAny F (e06_close hdom hT hg' hσ hτ0 hP hn hl1 hR1 h06))

end Close

/-! ## (A-L0) the view V5 -/

section V5
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.ViewGen Minimality.LexCell
  Minimality.T24.ViewCell Minimality.OffBandT2Res8

variable {x : Fin 7 → ℝ³}

/-- Level 0 of V5: `w0 = d (x5 - x0) + (1 - d)(x5 - x2)`, the line of the planes 025 and 126 through `x2`. -/
noncomputable def frV5 (x : Fin 7 → ℝ³) (d : ℝ) : ℝ³ := d • (x 5 - x 0) + (1 - d) • (x 5 - x 2)

/-- The levels of V5: `(w0, x3 - x0, x0 - x4)`. -/
def levV5 : Fin 3 → Lev := ![.free, .pair 3 0, .pair 0 4]

private theorem frV5_inner (F : S0xFac 9 s0x_S24 x) (d : ℝ) (k : Fin 9) :
    ⟪F.N k, frV5 x d⟫ = d * (F.f k (x 5) - F.f k (x 0)) + (1 - d) * (F.f k (x 5) - F.f k (x 2)) := by
  unfold frV5
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

/-- **(A-L0) V5 view lemma**: facet signs at level 0 (`025`, `126` edge-on; up = `235`, `236`), facet `126`
down at level 1, rim `2 5 3 6` with `zeta5 = zeta3 < zeta6 < zeta2` and the tie broken at level 1. -/
private theorem lexAny_of_v5 (F : S0xFac 9 s0x_S24 x) (d : ℝ)
    (f0 : ⟪F.N 0, frV5 x d⟫ < 0) (f1 : ⟪F.N 1, frV5 x d⟫ < 0) (f2 : ⟪F.N 2, frV5 x d⟫ = 0)
    (f3 : ⟪F.N 3, frV5 x d⟫ < 0) (f4 : ⟪F.N 4, frV5 x d⟫ < 0) (f5 : ⟪F.N 5, frV5 x d⟫ = 0)
    (f5' : ⟪F.N 5, x 3 - x 0⟫ < 0) (f6 : 0 < ⟪F.N 6, frV5 x d⟫) (f7 : 0 < ⟪F.N 7, frV5 x d⟫)
    (f8 : ⟪F.N 8, frV5 x d⟫ < 0)
    (h53 : ⟪x 5, frV5 x d⟫ = ⟪x 3, frV5 x d⟫) (h53' : ⟪x 5, x 3 - x 0⟫ < ⟪x 3, x 3 - x 0⟫)
    (h36 : ⟪x 3, frV5 x d⟫ < ⟪x 6, frV5 x d⟫) (h62 : ⟪x 6, frV5 x d⟫ < ⟪x 2, frV5 x d⟫) :
    Gen.LexAny F :=
  lexAny_of_cells F levV5 ![frV5 x d, 0, 0]
    [[[(0, 0, .neg)]], [[(1, 0, .neg)]], [[(2, 0, .zero)]], [[(3, 0, .neg)]], [[(4, 0, .neg)]],
      [[(5, 0, .zero)]], [[(5, 1, .neg)]], [[(6, 0, .pos)]], [[(7, 0, .pos)]], [[(8, 0, .neg)]]]
    ⟨f0, f1, f2, f3, f4, f5, f5', f6, f7, f8⟩
    [[(5, 3, 0, .zero)], [(5, 3, 1, .neg)], [(3, 6, 0, .neg)], [(6, 2, 0, .neg)]] ⟨h53, h53', h36, h62⟩
    [] trivial [] trivial (by decide)

end V5

/-! ## (A-L1) identities -/

section Abs
variable {α β u : ℝ³}

/-- (I1, abstract) `⟪x3 - x5, w0⟫ = 0` on the pins: `x3 - x5 = s α + (t - 1) β`, `w0 = d β + (1 - d) u`. -/
private theorem v5_I1_abs {s t d : ℝ} (P1 : ⟪u, α⟫ = 0) (P2 : ⟪u, β⟫ = 0)
    (P4 : s * ⟪α, β⟫ + (t - 1) * ⟪β, β⟫ = 0) :
    ⟪s • α + (t - 1) • β, d • β + (1 - d) • u⟫ = 0 := by
  have hαu : ⟪α, u⟫ = 0 := by rw [real_inner_comm]; exact P1
  have hβu : ⟪β, u⟫ = 0 := by rw [real_inner_comm]; exact P2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hαu, hβu]
  linear_combination d * P4

/-- (I2, abstract) `t (t-1) (zeta2 - zeta6) = d (s-1)(s+t-1)|α|² + t (t-1)(1 - lam)(d - 1)|u|²`. -/
private theorem v5_I2_abs {s t lam d : ℝ} (P1 : ⟪u, α⟫ = 0) (P2 : ⟪u, β⟫ = 0)
    (P3 : (s - 1) * ⟪α, α⟫ + t * ⟪α, β⟫ = 0) (P4 : s * ⟪α, β⟫ + (t - 1) * ⟪β, β⟫ = 0) :
    t * (t - 1) * ⟪β - α + (lam - 1) • u, d • β + (1 - d) • u⟫ =
      d * (s - 1) * (s + t - 1) * ⟪α, α⟫ + t * (t - 1) * (1 - lam) * (d - 1) * ⟪u, u⟫ := by
  have hαu : ⟪α, u⟫ = 0 := by rw [real_inner_comm]; exact P1
  have hβu : ⟪β, u⟫ = 0 := by rw [real_inner_comm]; exact P2
  simp only [inner_add_left, inner_sub_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hαu, hβu, P2]
  linear_combination d * t * P4 - d * (s + t - 1) * P3

/-- (I3, abstract) `zeta6 - zeta3 = lam (lam d - 1)|u|² + d (z2 - z6)` (`z` at view `x6 - x3`). -/
private theorem v5_I3_abs {s t lam d : ℝ} (P1 : ⟪u, α⟫ = 0) (P2 : ⟪u, β⟫ = 0)
    (P3 : (s - 1) * ⟪α, α⟫ + t * ⟪α, β⟫ = 0) :
    ⟪(1 - s) • α - t • β - lam • u, d • β + (1 - d) • u⟫ =
      lam * (lam * d - 1) * ⟪u, u⟫ + d * ⟪β - α + (lam - 1) • u, (1 - s) • α - t • β - lam • u⟫ := by
  have hαu : ⟪α, u⟫ = 0 := by rw [real_inner_comm]; exact P1
  have hβu : ⟪β, u⟫ = 0 := by rw [real_inner_comm]; exact P2
  have hBA : ⟪β, α⟫ = ⟪α, β⟫ := real_inner_comm _ _
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hαu, hβu, P1, P2, hBA]
  linear_combination (-d) * P3

end Abs

/-! ## (A-L1) the V5 letters on the pinned family -/

section Pts
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.OffBandT2Res8
variable {x : Fin 7 → ℝ³}

/-- Facet values on the `tauB = 0` family: the two forms of `⟪N k, w0⟫`, the position of `x5`
(`x5 - x1 = d (x0 - x1) + e (x2 - x1) + f (x6 - x1)`), the 64 // 52 relation and `x3`. -/
theorem v5_rel (F : S0xFac 9 s0x_S24 x) {s t lam d e f : ℝ} (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (k : Fin 9) :
    ⟪F.N k, frV5 x d⟫ = d * (F.f k (x 5) - F.f k (x 0)) + (1 - d) * (F.f k (x 5) - F.f k (x 2)) ∧
    ⟪F.N k, frV5 x d⟫ =
      (d + e - 1) * F.f k (x 2) + f * F.f k (x 6) - (d + e + f - 1) * F.f k (x 1) ∧
    F.f k (x 5) = d * F.f k (x 0) + e * F.f k (x 2) + f * F.f k (x 6) - (d + e + f - 1) * F.f k (x 1) ∧
    F.f k (x 4) - F.f k (x 6) = lam * (F.f k (x 5) - F.f k (x 2)) ∧
    F.f k (x 3) - F.f k (x 0) = s * (F.f k (x 4) - F.f k (x 0)) + t * (F.f k (x 5) - F.f k (x 0)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i : Fin 7, F.f k (x i) = ⟪F.N k, x i⟫ + c :=
    ⟨F.f k (x 0) - ⟪F.N k, x 0⟫, fun i => by
      have := F.hN k (x i) (x 0); rw [inner_sub_right] at this; linarith⟩
  have hD := frV5_inner F d k
  have E6 := congrArg (fun v => ⟪F.N k, v⟫) h6
  have E1 := congrArg (fun v => ⟪F.N k, v⟫) h1
  have E3 := congrArg (fun v => ⟪F.N k, v⟫) hx3
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at E6 E1 E3
  have h5 : F.f k (x 5) =
      d * F.f k (x 0) + e * F.f k (x 2) + f * F.f k (x 6) - (d + e + f - 1) * F.f k (x 1) := by
    simp only [hc]; linear_combination E1 + f * E6
  refine ⟨hD, by rw [hD]; linear_combination h5, h5, ?_, ?_⟩
  · simp only [hc]; linear_combination E6
  · simp only [hc]; linear_combination E3

/-- **V5 on the pinned X = 0 family** (`a = lam d > 1`, `d > 1`, `z6 <= z2` at `x6 - x3`). -/
private theorem v5_close (F : S0xFac 9 s0x_S24 x) {s t lam d e f : ℝ} (hs : 1 < s) (ht : 1 < t)
    (hl : 0 < lam) (hd : 1 < d) (ha : 1 < lam * d) (he : 1 < e) (hf : 0 < f)
    (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hP : X0Pins x)
    (hbr : ⟪x 6, x 6 - x 3⟫ ≤ ⟪x 2, x 6 - x 3⟫) : Gen.LexAny F := by
  have n40 : x 4 ≠ x 0 := (fac_ne F 0 (i := 0) (j := 4) (by decide) (by decide)).symm
  have n52 : x 5 ≠ x 2 := (fac_ne F 5 (i := 2) (j := 5) (by decide) (by decide)).symm
  have n53 : x 5 ≠ x 3 := (fac_ne F 7 (i := 3) (j := 5) (by decide) (by decide)).symm
  have hl1 := lam_lt_one hs ht hl n40 h6 hx3 hP hbr
  obtain ⟨P3, P4'⟩ := pins_abs hx3 hP
  have P1 := hP.1
  have P2 := hP.2.1
  have P4 := hP.2.2.2
  have hA : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 n40)
  have hU : 0 < ⟪x 5 - x 2, x 5 - x 2⟫ := real_inner_self_pos.2 (sub_ne_zero.2 n52)
  have hW : 0 < d + e + f - 1 := by linarith only [hd, he, hf]
  have hDE : 0 < d + e - 1 := by linarith only [hd, he]
  -- facet signs at level 0
  have f0 : ⟪F.N 0, frV5 x d⟫ < 0 := by
    obtain ⟨-, hG, -, -, -⟩ := v5_rel F h6 h1 hx3 0
    rw [hG, F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
    have n := F.neg 0 6 (by decide)
    linarith only [mul_pos hf (neg_pos.2 n)]
  have f1 : ⟪F.N 1, frV5 x d⟫ < 0 := by
    obtain ⟨-, hG, -, -, -⟩ := v5_rel F h6 h1 hx3 1
    rw [hG, F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    have n := F.neg 1 2 (by decide)
    linarith only [mul_pos hDE (neg_pos.2 n)]
  have f2 : ⟪F.N 2, frV5 x d⟫ = 0 := by
    obtain ⟨hD, -, -, -, -⟩ := v5_rel F h6 h1 hx3 2
    rw [hD, F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring
  have f3 : ⟪F.N 3, frV5 x d⟫ < 0 := by
    obtain ⟨hD, -, -, -, -⟩ := v5_rel F h6 h1 hx3 3
    rw [hD, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]
    have n := F.neg 3 2 (by decide)
    linarith only [mul_pos (sub_pos.2 hd) (neg_pos.2 n)]
  have f4 : ⟪F.N 4, frV5 x d⟫ < 0 := by
    obtain ⟨hD, -, -, R6, -⟩ := v5_rel F h6 h1 hx3 4
    rw [F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at R6
    have e52 : F.f 4 (x 5) = F.f 4 (x 2) := by
      have : lam * (F.f 4 (x 5) - F.f 4 (x 2)) = 0 := by linarith only [R6]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hl.ne'
      · linarith only [h]
    rw [hD, F.zero 4 0 (by decide), e52]
    have n := F.neg 4 2 (by decide)
    linarith only [mul_pos (by linarith only [hd] : (0 : ℝ) < d) (neg_pos.2 n)]
  have f5 : ⟪F.N 5, frV5 x d⟫ = 0 := by
    obtain ⟨-, hG, -, -, -⟩ := v5_rel F h6 h1 hx3 5
    rw [hG, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
  have f6 : 0 < ⟪F.N 6, frV5 x d⟫ := by
    obtain ⟨hD, -, -, -, -⟩ := v5_rel F h6 h1 hx3 6
    rw [hD, F.zero 6 2 (by decide), F.zero 6 5 (by decide)]
    have n := F.neg 6 0 (by decide)
    linarith only [mul_pos (by linarith only [hd] : (0 : ℝ) < d) (neg_pos.2 n)]
  have f7 : 0 < ⟪F.N 7, frV5 x d⟫ := by
    obtain ⟨-, hG, -, -, -⟩ := v5_rel F h6 h1 hx3 7
    rw [hG, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    have n := F.neg 7 1 (by decide)
    linarith only [mul_pos hW (neg_pos.2 n)]
  have f8 : ⟪F.N 8, frV5 x d⟫ < 0 := by
    obtain ⟨hD, -, -, R6, -⟩ := v5_rel F h6 h1 hx3 8
    rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at R6
    have e52 : F.f 8 (x 5) = F.f 8 (x 2) := by
      have : lam * (F.f 8 (x 5) - F.f 8 (x 2)) = 0 := by linarith only [R6]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hl.ne'
      · linarith only [h]
    have hf8 := f8_letter F hs (by linarith only [ht]) hl (by linarith only [hd]) he hf h6 h1 hx3
    rw [hD, e52]
    linarith only [mul_pos (by linarith only [hd] : (0 : ℝ) < d) (sub_pos.2 hf8)]
  -- facet 126 at level 1
  have f5' : ⟪F.N 5, x 3 - x 0⟫ < 0 := by
    obtain ⟨-, -, h5, R6, R3⟩ := v5_rel F h6 h1 hx3 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h5
    rw [F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at R6
    have e5 : F.f 5 (x 5) = d * F.f 5 (x 0) := by linarith only [h5]
    have e4 : F.f 5 (x 4) = lam * d * F.f 5 (x 0) := by linear_combination R6 + lam * e5
    have key : F.f 5 (x 3) - F.f 5 (x 0) = F.f 5 (x 0) * (s * (lam * d - 1) + t * (d - 1)) := by
      linear_combination R3 + s * e4 + t * e5
    rw [← F.hN, key]
    have n := F.neg 5 0 (by decide)
    have hk : 0 < s * (lam * d - 1) + t * (d - 1) := by
      linarith only [mul_pos (by linarith only [hs] : (0 : ℝ) < s) (sub_pos.2 ha),
        mul_pos (by linarith only [ht] : (0 : ℝ) < t) (sub_pos.2 hd)]
    linarith only [mul_pos hk (neg_pos.2 n)]
  -- rim letters
  have hfr : frV5 x d = d • (x 5 - x 0) + (1 - d) • (x 5 - x 2) := rfl
  have e35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, hx3]; module
  have e26 : x 2 - x 6 = (x 5 - x 0) - (x 4 - x 0) + (lam - 1) • (x 5 - x 2) := by
    have : x 2 - x 6 = (x 4 - x 6) - (x 4 - x 0) + (x 5 - x 0) - (x 5 - x 2) := by abel
    rw [this, h6]; module
  have e63 : x 6 - x 3 = (1 - s) • (x 4 - x 0) - t • (x 5 - x 0) - lam • (x 5 - x 2) := by
    have : x 6 - x 3 = (x 4 - x 0) - (x 4 - x 6) - (x 3 - x 0) := by abel
    rw [this, h6, hx3]; module
  have h53 : ⟪x 5, frV5 x d⟫ = ⟪x 3, frV5 x d⟫ := by
    have : ⟪x 3 - x 5, frV5 x d⟫ = 0 := by rw [e35, hfr]; exact v5_I1_abs P1 P2 P4'
    rw [inner_sub_left] at this; linarith only [this]
  have h53' : ⟪x 5, x 3 - x 0⟫ < ⟪x 3, x 3 - x 0⟫ := by
    have e : x 3 - x 0 = (x 5 - x 0) - (x 5 - x 3) := by abel
    have hv : ⟪x 5 - x 3, x 5 - x 0⟫ = 0 := by
      rw [real_inner_comm, ← neg_sub (x 3) (x 5), inner_neg_right, P4, neg_zero]
    have : ⟪x 5 - x 3, x 3 - x 0⟫ < 0 := by
      rw [e, inner_sub_right, hv, zero_sub, neg_neg_iff_pos]
      exact real_inner_self_pos.2 (sub_ne_zero.2 n53)
    rw [inner_sub_left] at this; linarith only [this]
  have h62 : ⟪x 6, frV5 x d⟫ < ⟪x 2, frV5 x d⟫ := by
    have hid : t * (t - 1) * ⟪x 2 - x 6, frV5 x d⟫ =
        d * (s - 1) * (s + t - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ +
          t * (t - 1) * (1 - lam) * (d - 1) * ⟪x 5 - x 2, x 5 - x 2⟫ := by
      rw [e26, hfr]; exact v5_I2_abs P1 P2 P3 P4'
    have htt : 0 < t * (t - 1) := mul_pos (by linarith only [ht]) (by linarith only [ht])
    have k1 : 0 < d * (s - 1) * (s + t - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ :=
      mul_pos (mul_pos (mul_pos (by linarith only [hd]) (by linarith only [hs]))
        (by linarith only [hs, ht])) hA
    have k2 : 0 ≤ t * (t - 1) * (1 - lam) * (d - 1) * ⟪x 5 - x 2, x 5 - x 2⟫ :=
      mul_nonneg (mul_nonneg (mul_nonneg htt.le (by linarith only [hl1])) (by linarith only [hd])) hU.le
    have hpos : 0 < t * (t - 1) * ⟪x 2 - x 6, frV5 x d⟫ := by rw [hid]; linarith only [k1, k2]
    have := (pos_iff_pos_of_mul_pos hpos).1 htt
    rw [inner_sub_left] at this; linarith only [this]
  have h36 : ⟪x 3, frV5 x d⟫ < ⟪x 6, frV5 x d⟫ := by
    have hid : ⟪x 6 - x 3, frV5 x d⟫ =
        lam * (lam * d - 1) * ⟪x 5 - x 2, x 5 - x 2⟫ + d * ⟪x 2 - x 6, x 6 - x 3⟫ := by
      rw [e63, e26, hfr]; exact v5_I3_abs P1 P2 P3
    have h26 : 0 ≤ ⟪x 2 - x 6, x 6 - x 3⟫ := by rw [inner_sub_left]; linarith only [hbr]
    have k1 : 0 < lam * (lam * d - 1) * ⟪x 5 - x 2, x 5 - x 2⟫ :=
      mul_pos (mul_pos hl (sub_pos.2 ha)) hU
    have : 0 < ⟪x 6 - x 3, frV5 x d⟫ := by
      rw [hid]; linarith only [k1, mul_nonneg (by linarith only [hd] : (0 : ℝ) ≤ d) h26]
    rw [inner_sub_left] at this; linarith only [this]
  exact lexAny_of_v5 F d f0 f1 f2 f3 f4 f5 f5' f6 f7 f8 h53 h53' h36 h62

end Pts

/-! ## (A-L2, A-L3) `Q45HalfPred` gives `a, d > 1`; the merge -/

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
  Minimality.RimCell Minimality.OffBandT2Res8

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- (A-L2) On `x4 - x6 = lam (x5 - x2)` (so `kJ = 0`), `Q45HalfPred` forces `a > 1` and `d > 1`
(third clause of `Q45HalfHyp`, read through `f5_frame`). -/
private theorem q45_ad (hdom : CoreRestDomain x F s t) {lam : ℝ}
    (ha : frameY x 1 0 2 6 4 0 = lam * frameY x 1 0 2 6 5 0)
    (hb : frameY x 1 0 2 6 4 1 = lam * (frameY x 1 0 2 6 5 1 - 1))
    (hc : frameY x 1 0 2 6 4 2 = 1 + lam * frameY x 1 0 2 6 5 2)
    (hq : T24.Q45HalfPred F) : 1 < frameY x 1 0 2 6 4 0 ∧ 1 < frameY x 1 0 2 6 5 0 := by
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hdom
  have H := facts_of_fac F hs ht hx3
  have hE := frameE_det_ne_of_fac F
  have hk : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 := by
    rw [det3_g x 1 0 2 6 hE 5 6 2 6 4 6]
    have : (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 6, frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6,
        frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]
      simp [ha, hb, hc]
      ring
    rw [this, mul_zero]
  obtain ⟨h4, h5⟩ := (hq s t hs ht (by linarith [H.hst]) hx3).2.2 hk
  have f5 : ∀ i : Fin 7, ⟪F.N 5, x i - x 0⟫ < 0 → 1 < frameY x 1 0 2 6 i 0 := by
    intro i hi
    have k := F.hN 5 (x i) (x 0)
    rw [f5_frame F hE i] at k
    have h0 := F.neg 5 0 (by decide)
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg (sub_nonneg.2 hcon) (neg_nonneg.2 h0.le)]
  exact ⟨f5 4 h4, f5 5 h5⟩

/-- **x0_close_q45 (A-L3)**: the `x0_close_rows` hypotheses (no `p ≠ a`), `tauB = 0`, `Q45HalfPred`, and not
(branch 1 with `N_z < 0`): contradiction.  Branch 1 with `N_z >= 0` by V1 (`x0_close`), branches 2 / 3 by V5. -/
private theorem x0_close_q45 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x) (hLD : 0 ≤ LamD (Yf x))
    (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F) (hσ : sigma542 F = 0)
    (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hpat : (⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫))
    (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0) (hq : T24.Q45HalfPred F)
    (hb1 : ¬ ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∧
      NzY (frameY x 1 0 2 6) < 0))
    (hNR : ¬ HasInwardMotion (univ.image x)) : False := by
  have hP := OffBandT2X0Final.x0Pins_of_rows' hdom hT hL hLD hg' hst hσ hτ0 hNR
  obtain ⟨hs1, ht1, hl0, hd, he, hf, ha, hc, hv, h1⟩ := x0_data hdom hT hg' hσ hτ0
  have hbr23 : ⟪x 6, x 6 - x 3⟫ ≤ ⟪x 2, x 6 - x 3⟫ → False := by
    intro hbr
    have hb : frameY x 1 0 2 6 4 1 =
        frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 5 1 - 1) * (frameY x 1 0 2 6 5 1 - 1) := by
      field_simp [(by linarith : (0 : ℝ) < frameY x 1 0 2 6 5 1 - 1).ne']
    obtain ⟨ha1, hd1⟩ := q45_ad hdom ha hb hc hq
    exact hNR (T24.EM.hasInwardMotion_of_lexAny F (OffBandT2X0Final.v5_close F hs1 ht1 hl0 hd1 (by rw [← ha]; exact ha1)
      he hf hv h1 hdom.2.2.2.2.2.2.1 hP hbr))
  rcases hpat with h | h | h
  · exact x0_close x F s t hdom hT hg' hσ h02 hτ0 hNR hP fun hneg => hb1 ⟨h, hneg⟩
  · exact hbr23 h.2.le
  · exact hbr23 h.1.symm.le

/-- **x0_close_final**: the `x0_close_rows` hypotheses (no `p ≠ a`, no `¬ Q45HalfPred`), `tauB = 0`, and not
(`Q45HalfPred` with branch 1 and `N_z < 0`): contradiction. -/
theorem x0_close_final (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x) (hLD : 0 ≤ LamD (Yf x))
    (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F) (hσ : sigma542 F = 0)
    (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hpat : (⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫))
    (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0)
    (hQ : ¬ (T24.Q45HalfPred F ∧
      (⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∧
        NzY (frameY x 1 0 2 6) < 0))
    (hNR : ¬ HasInwardMotion (univ.image x)) : False := by
  by_cases hq : T24.Q45HalfPred F
  · exact x0_close_q45 x F s t hdom hT hL hLD hg' hst hσ h02 hpat hτ0 hq (fun h => hQ ⟨hq, h⟩) hNR
  · exact OffBandT2X0Final.x0_close_all' x F s t hdom hT hL hLD hg' hst hσ hτ0 hq hNR

end Bridge

end Minimality.OffBandT2X0Final
