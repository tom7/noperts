module

public import Minimality.Type24OffOB1IK0N
public import Minimality.Type24OffOB1E26L

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the affine V2 facts on the K0 tie (job K0V2B)

nopert229 notes/RESMAP-OFFOB1.md section K0V2B.

Frame at `1` on `T = kJ = 0 ∩ S3` (`a4 ≥ 1`): `x 4 = (A, b4, c4)`, `x 5 = x 4 + λ (e2 - e6)` (`λ = b5 - b4 > 0`),
`x 3 - x 0 = s (x 4 - x 0) + t (x 5 - x 0)`, `σ = s + t > 1`, `M = A - 1 + b4 + c4`.
* `Δ ≥ 0` is `σ λ ≥ 1` (`k0o_delta`: `Δ a3 b4 c5 = M² (σ λ - 1)`).
* `025` up along `x 1 - x 4` (`k0o_f2`): `c5 ⟪N 2, x 1 - x 4⟫ = f2(x 1) (c4 - λ (M + 1))`, and
  `c4 < λ (M + 1)` from `σ λ ≥ 1` and the frame bracket `a4 c3 < a3 c4` (`(σ - 1) c4 < A t λ`).
* not (`235` down, `236` up) along `x 1 - x 4` (`k0o_67`): `a3 ⟪N 7, x 1 - x 4⟫ = f7(x 1) (a3 S - A (b3 + c3 - 1))`
  (`S = b4 + c4`), `(σ - 1) M ⟪N 6, x 1 - x 4⟫ = f6(x 6) (A s λ + (σ - 1) c5 - (σ - 1) M λ)`; `236` level-1 `≥ 0` is
  `(σ - 1) S ≥ A`, which with the same bracket makes `235` level-1 up.
Neither fact uses the metric (no tie, no `zK`).
* The rim on the plane `0345` (`k0o_h35`): `h3 - h5 = (σ - 1) p - s λ zK 4` along `x 1 - x 4` on the tie
  (`p = h5 - h0`), so `p ≤ 0` gives `5 < 0` and `p > 0` gives `0 < 5 < 3` (`k0o_50`, `k0o_53`).  The off-plane rim
  facts `K0V2Rim2` (they involve `2` or `6`) stay hypotheses (SAMPLED).  Residue `K0O0Res`, chain `OpenSpecialR44`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0O
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### Pure algebra -/

/-- **`Δ ≥ 0` is `σ λ ≥ 1`** in the frame at `1` on `T`. -/
theorem k0o_delta {A b4 c4 l s t w3 w4 w5 : ℝ} (hA : 1 ≤ A) (hb4 : 0 < b4) (hc5 : 0 < c4 - l) (hl : 0 < l)
    (hs : 0 < s) (ht : 0 < t)
    (hw3 : w3 * (1 + (s + t) * (A - 1)) = s * b4 + t * (b4 + l) + (s * c4 + t * (c4 - l)) - 1)
    (hw4 : w4 * b4 = A + c4 - 1) (hw5 : w5 * (c4 - l) = A + (b4 + l) - 1)
    (hD : 0 ≤ w3 * w4 * w5 - w3 - w4 - w5 - 2) : 1 ≤ (s + t) * l := by
  have ha3 : 0 < 1 + (s + t) * (A - 1) := by nlinarith
  have hM : 0 < A - 1 + b4 + c4 := by linarith
  have key : (w3 * w4 * w5 - w3 - w4 - w5 - 2) * ((1 + (s + t) * (A - 1)) * b4 * (c4 - l)) =
      (A - 1 + b4 + c4) ^ 2 * ((s + t) * l - 1) := by
    linear_combination (w4 * b4 * (w5 * (c4 - l)) - b4 * (c4 - l)) * hw3 +
      ((s * b4 + t * (b4 + l) + (s * c4 + t * (c4 - l)) - 1) * (w5 * (c4 - l)) -
        (1 + (s + t) * (A - 1)) * (c4 - l)) * hw4 +
      ((s * b4 + t * (b4 + l) + (s * c4 + t * (c4 - l)) - 1) * (A + c4 - 1) -
        (1 + (s + t) * (A - 1)) * b4) * hw5
  have hp : 0 ≤ (A - 1 + b4 + c4) ^ 2 * ((s + t) * l - 1) := by
    rw [← key]; exact mul_nonneg hD (by positivity)
  by_contra h; push Not at h
  nlinarith [mul_pos (pow_pos hM 2) (by linarith : (0 : ℝ) < 1 - (s + t) * l)]

/-- **`c4 < λ (A + b4 + c4)`** from `σ λ ≥ 1` and the frame bracket `A c3 < a3 c4`. -/
theorem k0o_f2alg {A b4 c4 l s t : ℝ} (hA : 1 ≤ A) (hb4 : 0 < b4) (hc5 : 0 < c4 - l) (hl : 0 < l)
    (hs : 0 < s) (hst : 1 < s + t) (hσl : 1 ≤ (s + t) * l)
    (hb1 : A * (s * c4 + t * (c4 - l)) - (1 + (s + t) * (A - 1)) * c4 < 0) : c4 < l * (A + b4 + c4) := by
  have hc4 : 0 < c4 := by linarith
  have key : (s + t) * (c4 - l * (A + b4 + c4)) < 0 := by
    nlinarith [mul_nonneg hc4.le (by linarith : (0 : ℝ) ≤ (s + t) * l - 1), mul_pos (mul_pos (by linarith : (0 : ℝ) < A) hs) hl,
      mul_pos (mul_pos hb4 (by linarith : (0 : ℝ) < s + t)) hl]
  by_contra h; push Not at h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + t) (by linarith : (0 : ℝ) ≤ c4 - l * (A + b4 + c4))]

/-- `236` level-1 `≥ 0` (`(σ - 1) S ≥ A`) forces the `235` bracket negative: `A s λ + (σ - 1) c5 < (σ - 1) M λ`. -/
theorem k0o_67alg {A b4 c4 l s t : ℝ} (hl : 0 < l)
    (hb1 : A * (s * c4 + t * (c4 - l)) - (1 + (s + t) * (A - 1)) * c4 < 0)
    (h7 : A ≤ (s + t - 1) * (b4 + c4)) :
    A * s * l + (s + t - 1) * (c4 - l) < (s + t - 1) * (A - 1 + b4 + c4) * l := by
  nlinarith [mul_le_mul_of_nonneg_left h7 hl.le]

/-! ### The frame on `T` -/

/-- The frame at `1` on `T`: `a5 = a4`, `c5 = c4 - λ`, `λ > 0`, and the coordinates of `x 3`. -/
theorem k0o_frame (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX0 x 5 = oblX0 x 4 ∧ oblX6 x 5 = oblX6 x 4 - (oblX2 x 5 - oblX2 x 4) ∧ 0 < oblX2 x 5 - oblX2 x 4 ∧
      oblX0 x 3 = 1 + (s + t) * (oblX0 x 4 - 1) ∧
      oblX2 x 3 = s * oblX2 x 4 + t * (oblX2 x 4 + (oblX2 x 5 - oblX2 x 4)) ∧
      oblX6 x 3 = s * oblX6 x 4 + t * (oblX6 x 4 - (oblX2 x 5 - oblX2 x 4)) := by
  have hA := k0_a45_of_s3 F hkJ hS3 h4
  have hσ := e40_sig F hkJ hS3 h4
  have hl := e40_mu F hkJ hS3 h4 hbr
  obtain ⟨ha, hb, hc⟩ := e26L_coords F hdec
  refine ⟨hA.symm, by linarith, hl, ?_, by rw [hb]; ring, ?_⟩
  · rw [← hA] at ha; linarith
  · rw [hc]; congr 1; congr 1; linarith

/-! ### Fact 1: `025` up along `x 1 - x 4` -/

/-- **`025` up along `x 1 - x 4`** on `T` under `CbarIn` and the frame bracket `a4 c3 < a3 c4`. -/
theorem k0o_f2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hC : CbarIn x) :
    0 < ⟪F.N 2, x 1 - x 4⟫ := by
  have T := M4.type24OfFac F
  obtain ⟨hA5, hc5e, hl, ha3, hb3, hc3⟩ := k0o_frame F hkJ hS3 h4 hbr hdec
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have ha3p : 0 < oblX0 x 3 := T.X0_pos (by decide)
  obtain ⟨hw3, hw4, hw5, hD⟩ := hC
  have e3 : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    rw [omega3, div_mul_cancel₀ _ ha3p.ne']
  have e4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    rw [omega4, div_mul_cancel₀ _ hb4.ne']
  have e5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
    rw [omega5, div_mul_cancel₀ _ hc5.ne']
  rw [ha3, hb3, hc3] at e3
  rw [hc5e, hA5] at e5
  rw [hc5e] at hc5
  have hσl := k0o_delta h4 hb4 hc5 hl hs ht e3 e4 (by rw [e5]; ring) hD
  rw [ha3, hc3] at hb1
  have hF := k0o_f2alg h4 hb4 hc5 hl hs hst hσl (by linarith)
  -- the facet `025` in the frame
  have ev4 := M4.fac_eval F 2 4
  have ev5 := M4.fac_eval F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev4 ev5
  rw [F.zero 2 5 (by decide), hA5, hc5e] at ev5
  have h1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have key : (oblX6 x 4 - (oblX2 x 5 - oblX2 x 4)) * ⟪F.N 2, x 1 - x 4⟫ =
      F.f 2 (x 1) * (oblX6 x 4 - (oblX2 x 5 - oblX2 x 4) * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4)) := by
    rw [F.inner_sub]
    linear_combination (-(oblX6 x 4 - (oblX2 x 5 - oblX2 x 4))) * ev4 + (oblX6 x 4) * ev5
  have hp : 0 < (oblX6 x 4 - (oblX2 x 5 - oblX2 x 4)) * ⟪F.N 2, x 1 - x 4⟫ := by
    rw [key]; exact mul_pos_of_neg_of_neg h1 (by linarith)
  exact pos_of_mul_pos_right hp hc5.le

/-! ### Fact 2: not (`235` lex-down, `236` lex-up) in `V2` -/

theorem k0o_lex1 {a b c : ℝ} (h : LexPos3 a b c) : 0 ≤ a := by
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.ge

/-- **`236` level-1 `≥ 0` along `x 1 - x 4` makes `235` level-1 up** on `T` (frame bracket `a4 c3 < a3 c4`). -/
theorem k0o_67lev (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) {s t : ℝ}
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h7 : 0 ≤ ⟪F.N 7, x 1 - x 4⟫) : 0 < ⟪F.N 6, x 1 - x 4⟫ := by
  have T := M4.type24OfFac F
  obtain ⟨hA5, hc5e, hl, ha3, hb3, hc3⟩ := k0o_frame F hkJ hS3 h4 hbr hdec
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have ha3p : 0 < oblX0 x 3 := T.X0_pos (by decide)
  -- facet `236`
  have g3 := M4.fac_eval F 7 3
  have g4 := M4.fac_eval F 7 4
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at g3 g4
  rw [F.zero 7 3 (by decide)] at g3
  have k1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have key7 : oblX0 x 3 * ⟪F.N 7, x 1 - x 4⟫ = F.f 7 (x 1) *
      (oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) - oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1)) := by
    rw [F.inner_sub]
    linear_combination (-(oblX0 x 3)) * g4 + (oblX0 x 4) * g3
  have q7 : oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) - oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) ≤ 0 := by
    by_contra hq; push Not at hq
    have : oblX0 x 3 * ⟪F.N 7, x 1 - x 4⟫ < 0 := by rw [key7]; exact mul_neg_of_neg_of_pos k1 hq
    nlinarith [mul_nonneg ha3p.le h7]
  rw [ha3, hb3, hc3] at q7
  have hS : oblX0 x 4 ≤ (s + t - 1) * (oblX2 x 4 + oblX6 x 4) := by linarith
  rw [ha3, hc3] at hb1
  have hneg := k0o_67alg (A := oblX0 x 4) (b4 := oblX2 x 4) (c4 := oblX6 x 4) hl (by linarith) hS
  -- facet `235`
  have p := k0k_par F hkJ hS3 h4 (F.N 6)
  rw [F.inner_sub, F.inner_sub, F.inner_sub, F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at p
  have d := congrArg (fun w => ⟪F.N 6, w⟫) hdec
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at d
  rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at d
  have ev := M4.fac_eval F 6 4
  rw [F.zero 6 2 (by decide)] at ev
  have k6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
  have E1 : F.f 6 (x 4) - (oblX2 x 5 - oblX2 x 4) * F.f 6 (x 6) = 0 := by linarith
  have E2 : (s + t - 1) * F.f 6 (x 0) - s * F.f 6 (x 4) = 0 := by linarith
  have E3 : F.f 6 (x 4) - (F.f 6 (x 1) + oblX0 x 4 * (F.f 6 (x 0) - F.f 6 (x 1)) + oblX2 x 4 * (0 - F.f 6 (x 1)) +
      oblX6 x 4 * (F.f 6 (x 6) - F.f 6 (x 1))) = 0 := by linarith
  have key6 : (s + t - 1) * (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) * ⟪F.N 6, x 1 - x 4⟫ = F.f 6 (x 6) *
      (oblX0 x 4 * s * (oblX2 x 5 - oblX2 x 4) + (s + t - 1) * (oblX6 x 4 - (oblX2 x 5 - oblX2 x 4)) -
        (s + t - 1) * (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) * (oblX2 x 5 - oblX2 x 4)) := by
    rw [F.inner_sub]
    linear_combination (s * oblX0 x 4 - (s + t - 1) * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4)) * E1 +
      (oblX0 x 4) * E2 + (s + t - 1) * E3
  have hM : 0 < (s + t - 1) * (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) := by
    have := T.X6_pos (v := 4) (by decide)
    exact mul_pos (by linarith) (by linarith)
  have hp : 0 < (s + t - 1) * (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) * ⟪F.N 6, x 1 - x 4⟫ := by
    rw [key6]; exact mul_pos_of_neg_of_neg k6 (by linarith)
  exact pos_of_mul_pos_right hp hM.le

/-- **Fact 2 of `K0V2Hyp`**: not (`235` lex-down and `236` lex-up) in `V2`. -/
theorem k0o_67 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) {s t : ℝ}
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ¬ (FacLex F levN ![0, 0, 0] 6 false ∧ FacLex F levN ![0, 0, 0] 7 true) := by
  rintro ⟨l6, l7⟩
  have a7 : 0 ≤ ⟪F.N 7, x 1 - x 4⟫ := k0o_lex1 l7
  have a6 : 0 ≤ -⟪F.N 6, x 1 - x 4⟫ := k0o_lex1 l6
  linarith [k0o_67lev F hkJ hS3 h4 hbr hb1 hst hdec a7]

/-- The rim part of `K0V2Hyp` (metric; not derived). -/
def K0V2Rim (F : S0xFac 9 s0x_S24 x) : Prop :=
  (FacLex F levN ![0, 0, 0] 7 true → K0NA F) ∧
    (FacLex F levN ![0, 0, 0] 6 true → FacLex F levN ![0, 0, 0] 7 false → K0NB F) ∧
    (FacLex F levN ![0, 0, 0] 6 false → K0N5 F 2)

/-- **`K0V2Hyp` = the rim facts** on `T` under `CbarIn` and the frame brackets. -/
theorem k0V2Hyp_of_rim (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hC : CbarIn x)
    (hR : K0V2Rim F) : K0V2Hyp F :=
  ⟨k0o_f2 F hkJ hS3 h4 hbr hb1 hs ht hst hdec hC, k0o_67 F hkJ hS3 h4 hbr hb1 hst hdec, hR⟩

/-! ### The rim: the plane `0345` part -/

/-- The level-1 gap `p = h5 - h0` of `5` over `0` along `x 1 - x 4`. -/
noncomputable def k0oP (x : Fin 7 → ℝ³) : ℝ := ⟪x 5, x 1 - x 4⟫ - ⟪x 0, x 1 - x 4⟫

/-- **The plane identity** on the tie: `h3 - h5 = (σ - 1) p - s λ zK 4` along `x 1 - x 4`. -/
theorem k0o_h35 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3, x 1 - x 4⟫ - ⟪x 5, x 1 - x 4⟫ =
      (s + t - 1) * k0oP x - s * (oblX2 x 5 - oblX2 x 4) * zK x 4 := by
  have hp := k0k_par F hkJ hS3 h4 (x 1 - x 4)
  have hd := congrArg (fun w => ⟪x 1 - x 4, w⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at hd
  have hu : ⟪x 1 - x 4, x 6 - x 2⟫ = -zK x 4 := by
    have c1 := real_inner_comm (x 1) (x 6)
    have c2 := real_inner_comm (x 4) (x 6)
    have c3 := real_inner_comm (x 1) (x 2)
    have c4 := real_inner_comm (x 4) (x 2)
    have c5 := real_inner_comm (x 0) (x 6)
    have c6 := real_inner_comm (x 0) (x 2)
    simp only [zK, inner_sub_left, inner_sub_right] at h01 ⊢
    linarith
  rw [hu] at hp
  simp only [k0oP, inner_sub_right, real_inner_comm (x 1 - x 4)] at hp hd ⊢
  simp only [inner_sub_left] at hp hd ⊢
  linear_combination hd - s * hp

/-- **`p ≤ 0` puts `5` below `0`** in `V2` (level 2 `|x 0 - x 5|² > 0` at `p = 0`). -/
theorem k0o_50 (F : S0xFac 9 s0x_S24 x) (hp : k0oP x ≤ 0) : LexLt3 (zN F 5) (zN F 0) := by
  show LexPos3 (⟪x 0, x 1 - x 4⟫ - ⟪x 5, x 1 - x 4⟫) (⟪x 0, x 0 - x 5⟫ - ⟪x 5, x 0 - x 5⟫) _
  rcases hp.lt_or_eq with h | h
  · exact Or.inl (by simp only [k0oP] at h; linarith)
  · refine Or.inr ⟨by simp only [k0oP] at h; linarith, Or.inl ?_⟩
    have h05 : x 0 ≠ x 5 := fun e => absurd ((M4.type24OfFac F).inj e) (by decide)
    have := real_inner_self_pos.mpr (sub_ne_zero.mpr h05)
    rw [← inner_sub_left]; exact this

/-- **`p > 0` puts `0` below `5` and `5` below `3`** in `V2` (`zK 4 ≤ 0`, `σ > 1`, `s > 0`, `λ > 0`). -/
theorem k0o_53 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) {s t : ℝ}
    (hs : 0 < s) (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hz4 : zK x 4 ≤ 0)
    (hp : 0 < k0oP x) : LexLt3 (zN F 0) (zN F 5) ∧ LexLt3 (zN F 5) (zN F 3) := by
  have e := k0o_h35 F hkJ hS3 h4 h01 hdec
  have hl := e40_mu F hkJ hS3 h4 hbr
  refine ⟨Or.inl (by simp only [k0oP] at hp; show 0 < ⟪x 5, x 1 - x 4⟫ - ⟪x 0, x 1 - x 4⟫; linarith), Or.inl ?_⟩
  show 0 < ⟪x 3, x 1 - x 4⟫ - ⟪x 5, x 1 - x 4⟫
  rw [e]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < s + t - 1) hp, mul_nonneg (mul_pos hs hl).le (by linarith : (0 : ℝ) ≤ -zK x 4)]

/-- The rim facts left after the plane `0345` part (metric, involve `2` / `6`; not derived):
A (`236` up): `p ≤ 0 → 0 < 6 ∨ 3 < 6 ∨ 3 < 5`; B (`235` up, `236` down): `6 < 0 ∨ 3 < 5 ∨ 3 < 2` and
`p ≤ 0 → 0 < 6 ∨ 3 < 5 ∨ 3 < 2`; C (`235` down): `p > 0 → 5 < 2 ∨ 6 < 0`. -/
def K0V2Rim2 (F : S0xFac 9 s0x_S24 x) : Prop :=
  (FacLex F levN ![0, 0, 0] 7 true → k0oP x ≤ 0 →
      LexLt3 (zN F 0) (zN F 6) ∨ LexLt3 (zN F 3) (zN F 6) ∨ LexLt3 (zN F 3) (zN F 5)) ∧
    (FacLex F levN ![0, 0, 0] 6 true → FacLex F levN ![0, 0, 0] 7 false →
      (LexLt3 (zN F 6) (zN F 0) ∨ LexLt3 (zN F 3) (zN F 5) ∨ LexLt3 (zN F 3) (zN F 2)) ∧
      (k0oP x ≤ 0 → LexLt3 (zN F 0) (zN F 6) ∨ LexLt3 (zN F 3) (zN F 5) ∨ LexLt3 (zN F 3) (zN F 2))) ∧
    (FacLex F levN ![0, 0, 0] 6 false → 0 < k0oP x → LexLt3 (zN F 5) (zN F 2) ∨ LexLt3 (zN F 6) (zN F 0))

/-- **`K0V2Rim2 → K0V2Rim`** on the tie with `zK 4 ≤ 0` (`k0o_50`, `k0o_53`). -/
theorem k0V2Rim_of_rim2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) {s t : ℝ}
    (hs : 0 < s) (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hz4 : zK x 4 ≤ 0)
    (hR : K0V2Rim2 F) : K0V2Rim F := by
  obtain ⟨hA, hB, hC⟩ := hR
  have k53 := k0o_53 F hkJ hS3 h4 hbr h01 hs hst hdec hz4
  have k5 : LexLt3 (zN F 5) (zN F 0) ∨ LexLt3 (zN F 5) (zN F 3) := by
    rcases le_or_gt (k0oP x) 0 with hp | hp
    · exact Or.inl (k0o_50 F hp)
    · exact Or.inr (k53 hp).2
  refine ⟨fun l7 => ⟨?_, ?_⟩, fun l6 l7 => ⟨?_, ?_, ?_⟩, fun l6 => ?_⟩
  · rcases k5 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases le_or_gt (k0oP x) 0 with hp | hp
    · rcases hA l7 hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl (k53 hp).1)
  · rcases k5 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases (hB l6 l7).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rcases le_or_gt (k0oP x) 0 with hp | hp
    · rcases (hB l6 l7).2 hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl (k53 hp).1)
  · rcases le_or_gt (k0oP x) 0 with hp | hp
    · exact Or.inl (k0o_50 F hp)
    · rcases hC l6 hp with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

/-! ### The residue -/

/-- What is left of the K0 tie after K0V2B: `zK 5 ≤ 0`, a K0I tie, and `a4 = 1` with `zK 4 > 0` or `zK 4 ≤ 0` with
the off-plane V2 rim facts `K0V2Rim2` failing. -/
def K0O0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    zK x 5 ≤ 0 ∧ K0ITie F ∧ ((oblX0 x 4 = 1 ∧ 0 < zK x 4) ∨ (zK x 4 ≤ 0 ∧ ¬ K0V2Rim2 F))

/-- **`K0N0Res` gives `K0O0Res`** under `CbarIn` and the frame brackets (`k0V2Hyp_of_rim`, `k0V2Rim_of_rim2`). -/
theorem k0O0Res_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hC : CbarIn x)
    (hN : K0N0Res F) : K0O0Res F := by
  intro hkJ hS3 h01
  obtain ⟨hz5, hT, hor⟩ := hN hkJ hS3 h01
  refine ⟨hz5, hT, hor.imp id fun h => ⟨h.1, fun hR => h.2 ?_⟩⟩
  exact k0V2Hyp_of_rim F hkJ hS3 h4 hbr hb1 hs ht hst hdec hC
    (k0V2Rim_of_rim2 F hkJ hS3 h4 hbr h01 hs hst hdec h.1 hR)

/-- `Q45ResWR42` with the K0V2B leftover. -/
def Q45ResWR44 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR42 F ∧ K0O0Res F

/-- **`Q45ResWR42 ⊆ Q45ResWR44`** under `CbarIn` and the frame brackets. -/
theorem q45ResWR44_of_R42 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) (hC : CbarIn x) (h : Q45ResWR42 F) :
    Q45ResWR44 F := by
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := h.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨h, k0O0Res_of F h4 hbr hb1 hs ht hst hd hC h.2⟩

/-- [OPEN] **The special piece after K0V2B, Rupert form**: `OpenSpecialR42` with `Q45ResWR44` in place of
`Q45ResWR42` (equivalent to it: `openSpecialR44_iff_R42`). -/
def OpenSpecialR44 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR44 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR44 ↔ OpenSpecialR42` (`q45ResWR44_of_R42` with `CbarIn` from `HoleFull`). -/
theorem openSpecialR44_iff_R42 : OpenSpecialR44 ↔ OpenSpecialR42 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR44_of_R42 h4 b3 b1 hF.1.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR44 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R44 (h : OpenSpecialR44) : OpenSpecialQU :=
  openSpecialQU_of_R42 (openSpecialR44_iff_R42.1 h)

/-- [PROVED] Generic + special (after K0V2B) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R44 (h1 : OpenOB1) (h2 : OpenSpecialR44) : Open24Rupert :=
  open24Rupert_of_split_R42 h1 (openSpecialR44_iff_R42.1 h2)

end IK0O

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR44` (K0V2B). -/
theorem open24Rupert_of_cellCoverEmpty28_R44 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR44) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R42 hN (OSpec.openSpecialR44_iff_R42.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR44`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R44 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR44) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R42 hN (OSpec.openSpecialR44_iff_R42.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR44`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R44 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR44) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R42 hN (OSpec.openSpecialR44_iff_R42.1 hS)

end Minimality.T24.Cell
