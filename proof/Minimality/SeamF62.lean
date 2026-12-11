module

public import Minimality.SeamView32One

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamF62

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5
  Minimality.SeamRoute6 Minimality.Seam341 Minimality.Seam353 Minimality.Seam356
  Minimality.Seam330 Minimality.Seam337 Minimality.Seam358 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame Minimality.SeamView32One


/-! ### Pure algebra (Gram entries) -/

theorem f62_caseB_alg {A B s t g11 g12 g13 g22 g23 g33 : ℝ} (hB : 0 < B) (hA0 : 0 < A)
    (hAB : 0 < A - B) (hs : 1 < s) (ht : 1 < t) (hom : 0 < 1 - s * B)
    (h5 : g13 = 0) (h60 : 0 < g12)
    (ha5 : 0 ≤ (t - 1) * g33 - (1 - s * B) * g13 - s * A * g23)
    (ha56 : 0 ≤ g23)
    (h43 : 0 ≤ (s - 1) * (B * g12 - A * g22) + t * g23)
    (hcB : 0 ≤ (s - 1) * (B ^ 2 * g11 - 2 * A * B * g12 + A ^ 2 * g22)
      + (t - s + 1) * (B * g13 - A * g23) - t * g33) :
    0 < (1 - s * B) * g11 - (1 - s * A) * g12 - t * g13 := by
  subst h5
  have hs' : 0 < s - 1 := by linarith
  have ht' : 0 < t - 1 := by linarith
  have hK : 0 < (s - 1) * B ^ 2 * (t - 1) := by positivity
  have key : (s - 1) * B ^ 2 * (t - 1) * ((1 - s * B) * g11 - (1 - s * A) * g12 - t * 0) =
      (A - B) * (s - 1) * B * (t - 1) * g12
      + (1 - s * B) * t * ((t - 1) * g33 - (1 - s * B) * 0 - s * A * g23)
      + (1 - s * B) * A * (s + t - 1) * g23
      + (1 - s * B) * A * (t - 1) * ((s - 1) * (B * g12 - A * g22) + t * g23)
      + (1 - s * B) * (t - 1) * ((s - 1) * (B ^ 2 * g11 - 2 * A * B * g12 + A ^ 2 * g22)
        + (t - s + 1) * (B * 0 - A * g23) - t * g33) := by ring
  have p1 : 0 < (A - B) * (s - 1) * B * (t - 1) * g12 := by positivity
  have p2 := mul_nonneg (mul_nonneg hom.le (by linarith : (0:ℝ) ≤ t)) ha5
  have p3 := mul_nonneg (mul_nonneg (mul_nonneg hom.le hA0.le) (by linarith : (0:ℝ) ≤ s + t - 1)) ha56
  have p4 := mul_nonneg (mul_nonneg (mul_nonneg hom.le hA0.le) ht'.le) h43
  have p5 := mul_nonneg (mul_nonneg hom.le ht'.le) hcB
  have : 0 < (s - 1) * B ^ 2 * (t - 1) * ((1 - s * B) * g11 - (1 - s * A) * g12 - t * 0) := by
    rw [key]; linarith
  exact (mul_pos_iff_of_pos_left hK).1 this

theorem f62_caseCmain_alg {A B s t g11 g12 g13 g22 g23 g33 : ℝ} (hB : 0 < B) (hA0 : 0 < A)
    (hAB : 0 < A - B) (hs : 1 < s) (ht : 1 < t) (hom : 0 < 1 - s * B)
    (hN : s * t - 2 * (s + t - 1) ≤ 0)
    (h5 : g13 = 0) (h60 : 0 < g12)
    (ha5 : 0 ≤ (t - 1) * g33 - (1 - s * B) * g13 - s * A * g23)
    (ha56 : 0 ≤ g23)
    (h40p : 0 ≤ A * g22 - B * g12)
    (c2 : 0 ≤ -((s - 1) ^ 2 * (B ^ 2 * g11 - 2 * A * B * g12 + A ^ 2 * g22)
      + 2 * (s - 1) * t * (B * g13 - A * g23) + t ^ 2 * g33)
      + ((s - 1) * (B * g11 - A * g12) + t * g13)) :
    0 < (1 - s * B) * g11 - (1 - s * A) * g12 - t * g13 := by
  subst h5
  have hs' : 0 < s - 1 := by linarith
  have ht' : 0 < t - 1 := by linarith
  have hw : 0 < 1 - (s - 1) * B := by nlinarith
  have hK : 0 < (s - 1) * B * (1 - (s - 1) * B) * (t - 1) := by positivity
  have key : (s - 1) * B * (1 - (s - 1) * B) * (t - 1) *
      ((1 - s * B) * g11 - (1 - s * A) * g12 - t * 0) =
      (A - B) * (s - 1) * (1 - (s - 1) * B) * (t - 1) * g12
      + (1 - s * B) * t ^ 2 * ((t - 1) * g33 - (1 - s * B) * 0 - s * A * g23)
      + (1 - s * B) * A * t * (-(s * t - 2 * (s + t - 1))) * g23
      + (1 - s * B) * (s - 1) ^ 2 * A * (t - 1) * (A * g22 - B * g12)
      + (1 - s * B) * (t - 1) *
        (-((s - 1) ^ 2 * (B ^ 2 * g11 - 2 * A * B * g12 + A ^ 2 * g22)
          + 2 * (s - 1) * t * (B * 0 - A * g23) + t ^ 2 * g33)
          + ((s - 1) * (B * g11 - A * g12) + t * 0)) := by ring
  have p1 : 0 < (A - B) * (s - 1) * (1 - (s - 1) * B) * (t - 1) * g12 := by positivity
  have p2 := mul_nonneg (mul_nonneg hom.le (by positivity : (0:ℝ) ≤ t ^ 2)) ha5
  have p3 := mul_nonneg (mul_nonneg (mul_nonneg hom.le hA0.le) (by linarith : (0:ℝ) ≤ t))
    (mul_nonneg (neg_nonneg.2 hN) ha56)
  have p4 := mul_nonneg (mul_nonneg (mul_nonneg hom.le (by positivity : (0:ℝ) ≤ (s - 1) ^ 2))
    (mul_nonneg hA0.le ht'.le)) h40p
  have p5 := mul_nonneg (mul_nonneg hom.le ht'.le) c2
  have : 0 < (s - 1) * B * (1 - (s - 1) * B) * (t - 1) *
      ((1 - s * B) * g11 - (1 - s * A) * g12 - t * 0) := by
    rw [key]; nlinarith
  exact (mul_pos_iff_of_pos_left hK).1 this

/-- the named multiplier condition of Lemma C'-psd, cleared of denominators:
`M = a * B (t-1)^2 (s-1) (1-(s-1)B)` where `a = (A-B)/B - e A B s t N/(t-1)^2`. -/
def psdMult (A B s t : ℝ) : ℝ :=
  (t - 1) ^ 2 * (s - 1) * (1 - (s - 1) * B) * (A - B)
    - (1 - s * B) * A * B * s * t * (s * t - 2 * (s + t - 1))

/-- the report's form of the multiplier `a >= 0`, equivalent to `0 <= psdMult` -/
theorem psdMult_iff {A B s t : ℝ} (hB : 0 < B) (hs : 1 < s) (ht : 1 < t) (hom : 0 < 1 - s * B) :
    0 < (A - B) / B - ((1 - s * B) / ((s - 1) * B * (1 - (s - 1) * B))) * A * B * s * t *
      (s * t - 2 * (s + t - 1)) / (t - 1) ^ 2 ↔ 0 < psdMult A B s t := by
  have hs' : 0 < s - 1 := by linarith
  have ht' : 0 < t - 1 := by linarith
  have hw : 0 < 1 - (s - 1) * B := by nlinarith
  have hD : 0 < B * (t - 1) ^ 2 * (s - 1) * (1 - (s - 1) * B) := by positivity
  have e : (A - B) / B - ((1 - s * B) / ((s - 1) * B * (1 - (s - 1) * B))) * A * B * s * t *
      (s * t - 2 * (s + t - 1)) / (t - 1) ^ 2
      = psdMult A B s t / (B * (t - 1) ^ 2 * (s - 1) * (1 - (s - 1) * B)) := by
    have h1 : 1 - B * (s - 1) ≠ 0 := by nlinarith
    have h2 : 1 - (s - 1) * B ≠ 0 := hw.ne'
    unfold psdMult
    field_simp
  rw [e]
  exact div_pos_iff_of_pos_right hD

theorem f62_caseCpsd_alg {A B s t g11 g12 g13 g22 g23 g33 : ℝ} (hB : 0 < B) (hA0 : 0 < A)
    (hs : 1 < s) (ht : 1 < t) (hom : 0 < 1 - s * B)
    (hN : 0 < s * t - 2 * (s + t - 1)) (hM : 0 < psdMult A B s t)
    (h5 : g13 = 0) (h60 : 0 < g12)
    (ha5 : 0 ≤ (t - 1) * g33 - (1 - s * B) * g13 - s * A * g23)
    (h40p : 0 ≤ A * g22 - B * g12)
    (c2 : 0 ≤ -((s - 1) ^ 2 * (B ^ 2 * g11 - 2 * A * B * g12 + A ^ 2 * g22)
      + 2 * (s - 1) * t * (B * g13 - A * g23) + t ^ 2 * g33)
      + ((s - 1) * (B * g11 - A * g12) + t * g13))
    (hQ : 0 ≤ (s * A) ^ 2 * g22 - 2 * (s * A) * (t - 1) * g23 + (t - 1) ^ 2 * g33) :
    0 < (1 - s * B) * g11 - (1 - s * A) * g12 - t * g13 := by
  subst h5
  have hs' : 0 < s - 1 := by linarith
  have ht' : 0 < t - 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hw : 0 < 1 - (s - 1) * B := by nlinarith
  have hD : 0 < s * (t - 1) ^ 2 * (s - 1) * B * (1 - (s - 1) * B) := by positivity
  have key : s * (t - 1) ^ 2 * (s - 1) * B * (1 - (s - 1) * B) *
      ((1 - s * B) * g11 - (1 - s * A) * g12 - t * 0) =
      s * psdMult A B s t * g12
      + 2 * (t - 1) * (1 - s * B) * t * (s + t - 1) *
        ((t - 1) * g33 - (1 - s * B) * 0 - s * A * g23)
      + s * (1 - s * B) * A * (s + t - 1) ^ 2 * (A * g22 - B * g12)
      + s * (t - 1) ^ 2 * (1 - s * B) *
        (-((s - 1) ^ 2 * (B ^ 2 * g11 - 2 * A * B * g12 + A ^ 2 * g22)
          + 2 * (s - 1) * t * (B * 0 - A * g23) + t ^ 2 * g33)
          + ((s - 1) * (B * g11 - A * g12) + t * 0))
      + (1 - s * B) * t * (s * t - 2 * (s + t - 1)) *
        ((s * A) ^ 2 * g22 - 2 * (s * A) * (t - 1) * g23 + (t - 1) ^ 2 * g33) := by
    unfold psdMult; ring
  have p1 : 0 < s * psdMult A B s t * g12 := by positivity
  have p2 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht'.le)
    (mul_nonneg hom.le (by linarith : (0:ℝ) ≤ t))) (mul_nonneg (by linarith : (0:ℝ) ≤ s + t - 1) ha5)
  have p3 := mul_nonneg (mul_nonneg (mul_nonneg hs0.le hom.le) (mul_nonneg hA0.le
    (by positivity : (0:ℝ) ≤ (s + t - 1) ^ 2))) h40p
  have p4 := mul_nonneg (mul_nonneg (mul_nonneg hs0.le (by positivity : (0:ℝ) ≤ (t - 1) ^ 2)) hom.le) c2
  have p5 := mul_nonneg (mul_nonneg (mul_nonneg hom.le (by linarith : (0:ℝ) ≤ t)) hN.le) hQ
  have : 0 < s * (t - 1) ^ 2 * (s - 1) * B * (1 - (s - 1) * B) *
      ((1 - s * B) * g11 - (1 - s * A) * g12 - t * 0) := by
    rw [key]; nlinarith
  exact (mul_pos_iff_of_pos_left hD).1 this


/-! ### Bridge to the seam basis -/

section bridge
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

/-- N1 bridge: `(A - B) * Dv = det3 (x4 - x0) (x5 - x0) (x2 - x6)`. -/
theorem AB_bridge (C : Coord x B A s t) :
    (A - B) * Dv x = det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 6) := by
  rw [det_vb C 4 0 5 0 2 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  simp [cfx]; ring

/-- `A > B` from the determinant form (given `Dv > 0`), and conversely. -/
theorem AB_iff (C : Coord x B A s t) (hDv : 0 < Dv x) :
    0 < A - B ↔ 0 < det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 6) := by
  rw [← AB_bridge C]; exact (mul_pos_iff_of_pos_right hDv).symm

/-- **A > B proved** (Carbon A279): `(A - B) Dv = (d-1)(b+c) + (1-a)(e+f) * Delta` with `d > 1`,
`a <= 1` (from `not Q45Half`), `b, c, e, f > 0`. -/
theorem AB_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t B A : ℝ} (C : Coord x B A s t)
    (hs : 0 < s) (ht : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hD : 0 < Delta x) (hDv : 0 < Dv x) (hd : 1 < frameY x 1 0 2 6 5 0)
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) : 0 < A - B := by
  have H := fd_of F hx3
  have ha := a_le_one F hs (by linarith) (by linarith) hx3 hd hQ
  have e2 := Minimality.SeamRoute2.det3_frame
    (cvf (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t)
    (cvf_dec (frame_decomp209 (frameE_det_ne F) 4) (frame_decomp209 (frameE_det_ne F) 5) hx3)
    4 0 5 0 2 6
  have e3 : det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 6) = Delta x *
      ((frameY x 1 0 2 6 5 0 - 1) * (frameY x 1 0 2 6 4 1 + frameY x 1 0 2 6 4 2)
        + (1 - frameY x 1 0 2 6 4 0) * (frameY x 1 0 2 6 5 1 + frameY x 1 0 2 6 5 2)) := by
    rw [e2]; congr 1; simp [cvf]; ring
  have hp : 0 < (frameY x 1 0 2 6 5 0 - 1) * (frameY x 1 0 2 6 4 1 + frameY x 1 0 2 6 4 2)
        + (1 - frameY x 1 0 2 6 4 0) * (frameY x 1 0 2 6 5 1 + frameY x 1 0 2 6 5 2) := by
    nlinarith [mul_pos (sub_pos.2 hd) (add_pos H.hb H.hc),
      mul_nonneg (sub_nonneg.2 ha) (add_pos H.he H.hf).le]
  have : 0 < (A - B) * Dv x := by rw [AB_bridge C, e3]; exact mul_pos hD hp
  exact (mul_pos_iff_of_pos_right hDv).1 this

theorem row_ha5 (C : Coord x B A s t) :
    ⟪x 5 - x 0, x 2 - x 5⟫ = (t - 1) * gm x 2 2 - (1 - s * B) * gm x 0 2 - s * A * gm x 1 2 := by
  rw [C.ip 5 0 2 5 (by decide) (by decide) (by decide) (by decide)]; gev

theorem row_caseB (C : Coord x B A s t) :
    ⟪x 4 - x 5, x 3 - x 4⟫ = (s - 1) * (B ^ 2 * gm x 0 0 - 2 * A * B * gm x 0 1 + A ^ 2 * gm x 1 1)
      + (t - s + 1) * (B * gm x 0 2 - A * gm x 1 2) - t * gm x 2 2 := by
  rw [C.ip 4 5 3 4 (by decide) (by decide) (by decide) (by decide)]; gev

theorem row_c2 (C : Coord x B A s t) :
    -⟪x 2 - x 4, x 3 - x 4⟫ = -((s - 1) ^ 2 * (B ^ 2 * gm x 0 0 - 2 * A * B * gm x 0 1 + A ^ 2 * gm x 1 1)
      + 2 * (s - 1) * t * (B * gm x 0 2 - A * gm x 1 2) + t ^ 2 * gm x 2 2)
      + ((s - 1) * (B * gm x 0 0 - A * gm x 0 1) + t * gm x 0 2) := by
  rw [neg_inj.2 (C.ip 2 4 3 4 (by decide) (by decide) (by decide) (by decide))]; gev

theorem row_psd (x : Fin 7 → ℝ³) (A s t : ℝ) :
    0 ≤ (s * A) ^ 2 * gm x 1 1 - 2 * (s * A) * (t - 1) * gm x 1 2 + (t - 1) ^ 2 * gm x 2 2 := by
  have h : ⟪(s * A) • vb x 1 - (t - 1) • vb x 2, (s * A) • vb x 1 - (t - 1) • vb x 2⟫ =
      (s * A) ^ 2 * gm x 1 1 - 2 * (s * A) * (t - 1) * gm x 1 2 + (t - 1) ^ 2 * gm x 2 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, gm,
      real_inner_comm (vb x 2) (vb x 1)]
    ring
  rw [← h]; exact real_inner_self_nonneg

end bridge

/-! ### f62 from the coordinate rows -/

section f62
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

theorem f62_caseB_coord (C : Coord x B A s t) (hB : 0 < B) (hA0 : 0 < A) (hAB : 0 < A - B)
    (hs : 1 < s) (ht : 1 < t) (hom : 0 < 1 - s * B)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) (hcB : 0 ≤ ⟪x 4 - x 5, x 3 - x 4⟫) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  have g13 := r_h5 C h5
  have e := f62_eq C h5
  have := f62_caseB_alg (g11 := gm x 0 0) (g12 := gm x 0 1) (g13 := gm x 0 2) (g22 := gm x 1 1)
    (g23 := gm x 1 2) (g33 := gm x 2 2) hB hA0 hAB hs ht hom g13 (r_h60 C h60)
    (by linarith [r_ha5 C ha5]) (r_ha56 C ha56) (by linarith [r_h43 C h43])
    (by rw [← row_caseB C]; exact hcB)
  rw [e]; rw [g13] at this; linarith

theorem f62_caseCmain_coord (C : Coord x B A s t) (hB : 0 < B) (hA0 : 0 < A) (hAB : 0 < A - B)
    (hs : 1 < s) (ht : 1 < t) (hom : 0 < 1 - s * B) (hN : s * t - 2 * (s + t - 1) ≤ 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40p : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫) (c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  have g13 := r_h5 C h5
  have e := f62_eq C h5
  have := f62_caseCmain_alg (g11 := gm x 0 0) (g12 := gm x 0 1) (g13 := gm x 0 2) (g22 := gm x 1 1)
    (g23 := gm x 1 2) (g33 := gm x 2 2) hB hA0 hAB hs ht hom hN g13 (r_h60 C h60)
    (by linarith [r_ha5 C ha5]) (r_ha56 C ha56) (r_h40p C h40p)
    (by linarith [row_c2 C])
  rw [e]; rw [g13] at this; linarith

theorem f62_caseCpsd_coord (C : Coord x B A s t) (hB : 0 < B) (hA0 : 0 < A)
    (hs : 1 < s) (ht : 1 < t) (hom : 0 < 1 - s * B) (hN : 0 < s * t - 2 * (s + t - 1))
    (hM : 0 < psdMult A B s t)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h40p : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫) (c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  have g13 := r_h5 C h5
  have e := f62_eq C h5
  have := f62_caseCpsd_alg (g11 := gm x 0 0) (g12 := gm x 0 1) (g13 := gm x 0 2) (g22 := gm x 1 1)
    (g23 := gm x 1 2) (g33 := gm x 2 2) hB hA0 hs ht hom hN hM g13 (r_h60 C h60)
    (by linarith [r_ha5 C ha5]) (r_h40p C h40p)
    (by linarith [row_c2 C]) (row_psd x A s t)
  rw [e]; rw [g13] at this; linarith

end f62

/-! ### f62 from frame data -/

theorem f62_caseB_frame {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs1 : 1 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x) (hK1 : K1 x < 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) (hcB : 0 ≤ ⟪x 4 - x 5, x 3 - x 4⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  have hs : 0 < s := by linarith
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs (by linarith) hx3 hg
  have hpc0 := pc0_of F hx3 hs ht1 hD hK1
  have hDv := Dv_pos C hA0 hs ht1 hpc0
  exact f62_caseB_coord C hB hA0 (AB_pos F C hs ht1 hx3 hD hDv hd hQ) hs1 ht1 (one_sub_sB_pos F C hD hDv)
    h5 h60 ha5 ha56 h43 hcB

/-- case C': `N <= 0` (with `A > B`), or `N > 0` with the named PSD multiplier `psdMult > 0`
(for the coordinates of the seam basis). -/
theorem f62_caseCp_frame {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs1 : 1 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x) (hK1 : K1 x < 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40p : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫) (c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hC : s * t - 2 * (s + t - 1) ≤ 0 ∨
      (0 < s * t - 2 * (s + t - 1) ∧ ∀ B A : ℝ, Coord x B A s t → 0 < psdMult A B s t)) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  have hs : 0 < s := by linarith
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs (by linarith) hx3 hg
  have hpc0 := pc0_of F hx3 hs ht1 hD hK1
  have hDv := Dv_pos C hA0 hs ht1 hpc0
  have hom := one_sub_sB_pos F C hD hDv
  rcases hC with hN | ⟨hN, hM⟩
  · exact f62_caseCmain_coord C hB hA0 (AB_pos F C hs ht1 hx3 hD hDv hd hQ) hs1 ht1 hom hN h5 h60 ha5 ha56 h40p c2
  · exact f62_caseCpsd_coord C hB hA0 hs1 ht1 hom hN (hM B A C) h5 h60 ha5 h40p c2

/-! ### Wrappers -/

theorem isRupert_seam32_of_B'' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hD : 0 < Delta x) (L : SeamLitsB6' x F s t ∨ SeamLitsB7' x F s t)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) (hcB : 0 ≤ ⟪x 4 - x 5, x 3 - x 4⟫)
    :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨⟨hO, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  have hdl : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      (D53 x s t β α).dl < (D53 x s t β α).d0 := by
    rcases L with L | L
    · exact L.hdl
    · exact L.hdl
  obtain ⟨ht1, -, -⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd hdl
  have hK1 := K1_neg F hs1 ht hx3 hd hQ
  exact isRupert_seam32_frame' F hs1 ht1 hx3 hg hD hK1 h60 h5
    (f62_caseB_frame F hs1 ht1 hx3 hg hD hK1 h60 h5 ha5 ha56 h43 hcB hd hQ)

theorem isRupert_seam32_of_Cp'' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hD : 0 < Delta x) (L : SeamLitsC5' x F s t)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40p : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫) (c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0)
    (hC : s * t - 2 * (s + t - 1) ≤ 0 ∨
      (0 < s * t - 2 * (s + t - 1) ∧ ∀ B A : ℝ, Coord x B A s t → 0 < psdMult A B s t)) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨⟨hO, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  obtain ⟨ht1, -, -⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd
    (fun α β hq => (L.p2a α β hq).2.1)
  have hK1 := K1_neg F hs1 ht hx3 hd hQ
  exact isRupert_seam32_frame' F hs1 ht1 hx3 hg hD hK1 h60 h5
    (f62_caseCp_frame F hs1 ht1 hx3 hg hD hK1 h60 h5 ha5 ha56 h40p c2 hd hQ hC)

/-! ### Satisfiability instances of the pure lemmas (hypotheses jointly hold) -/

/-- case B: `B = 1/4, A = 1/2, s = 5/4, t = 2`, Gram `diag`-like with `g13 = g23 = 0`. -/
theorem sat386_B : ∃ (A B s t g11 g12 g13 g22 g23 g33 : ℝ), 0 < B ∧ 0 < A ∧ 0 < A - B ∧ 1 < s ∧ 1 < t ∧
    0 < 1 - s * B ∧ g13 = 0 ∧ 0 < g12 ∧
    0 ≤ (t - 1) * g33 - (1 - s * B) * g13 - s * A * g23 ∧ 0 ≤ g23 ∧
    0 ≤ (s - 1) * (B * g12 - A * g22) + t * g23 ∧
    0 ≤ (s - 1) * (B ^ 2 * g11 - 2 * A * B * g12 + A ^ 2 * g22)
      + (t - s + 1) * (B * g13 - A * g23) - t * g33 :=
  ⟨1/2, 1/4, 5/4, 2, 2, 1/10, 0, 1/100, 0, 1/100, by norm_num⟩

/-- case C' main: `N = -2 <= 0`. -/
theorem sat386_Cmain : ∃ (A B s t g11 g12 g13 g22 g23 g33 : ℝ), 0 < B ∧ 0 < A ∧ 0 < A - B ∧ 1 < s ∧
    1 < t ∧ 0 < 1 - s * B ∧ s * t - 2 * (s + t - 1) ≤ 0 ∧ g13 = 0 ∧ 0 < g12 ∧
    0 ≤ (t - 1) * g33 - (1 - s * B) * g13 - s * A * g23 ∧ 0 ≤ g23 ∧ 0 ≤ A * g22 - B * g12 ∧
    0 ≤ -((s - 1) ^ 2 * (B ^ 2 * g11 - 2 * A * B * g12 + A ^ 2 * g22)
      + 2 * (s - 1) * t * (B * g13 - A * g23) + t ^ 2 * g33)
      + ((s - 1) * (B * g11 - A * g12) + t * g13) :=
  ⟨1/2, 1/4, 5/4, 2, 2, 1/10, 0, 1/10, 0, 1/100, by norm_num⟩

/-- case C' psd: `N = 1 > 0`, `psdMult > 0`. -/
theorem sat386_Cpsd : ∃ (A B s t g11 g12 g13 g22 g23 g33 : ℝ), 0 < B ∧ 0 < A ∧ 1 < s ∧ 1 < t ∧
    0 < 1 - s * B ∧ 0 < s * t - 2 * (s + t - 1) ∧ 0 < psdMult A B s t ∧ g13 = 0 ∧ 0 < g12 ∧
    0 ≤ (t - 1) * g33 - (1 - s * B) * g13 - s * A * g23 ∧ 0 ≤ A * g22 - B * g12 ∧
    0 ≤ -((s - 1) ^ 2 * (B ^ 2 * g11 - 2 * A * B * g12 + A ^ 2 * g22)
      + 2 * (s - 1) * t * (B * g13 - A * g23) + t ^ 2 * g33)
      + ((s - 1) * (B * g11 - A * g12) + t * g13) ∧
    0 ≤ (s * A) ^ 2 * g22 - 2 * (s * A) * (t - 1) * g23 + (t - 1) ^ 2 * g33 :=
  ⟨1/2, 1/10, 3, 5, 10, 1/10, 0, 1/10, 0, 1/1000, by norm_num [psdMult]⟩

end Minimality.SeamF62
