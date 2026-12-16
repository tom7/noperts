module

public import Minimality.Type24Side
public import Minimality.HDNRim24
public import Minimality.M4Type24
public import Minimality.RimFromSigns
public import Minimality.Type24HoleReduce
public import Minimality.Type24A1Tie
public import Minimality.CornerFrame

@[expose] public section

/-!
# Cell1AxleDS: Theorem 8.10 (`isRupert_of_edgeView_depthSeparated_rim`) at the axle view `u_B = x5 - x0`

Witness (w727/axletest): view `u = x5 - x0`, axle `w = x0 = x5 - 1 • u`, rim `x5 x2 x1 x6 x4` (`k = 5`, `i0 = 0`),
middle `x3 = x4 + (1 - s) (x5 - x4) + (s + t - 1) u` (Lemma M decomposition `x3 - x0 = s (x4 - x0) + t (x5 - x0)`),
parallel pair: rim edge `x2 -> x1` (`a = 1`) with apex `x4` (`c = 4`), depths `z1 < z6 < z4 < z5 < z2`,
no horizontal double normal by Lemma HA (`noHDNRim_of_anti`); the antipodes of the four other edges are chosen by
the signs of `A2`, `B2` (all candidates are depth-outside their edge under the depth chain), the pair edge needs
`FootOK` (implied by the closed-form foot row `footOK_of_obtuse`).

Shape rows are in the oblique coordinates at vertex `1` (`a b c = X(4)`, `d e f = X(5)`); depth rows are inner
products with `u` (linear in the Gram entries of the frame, `depth_lin`); the foot row is quadratic in the Gram
entries.  `isRupert_axleDS` has `0 < det24 x` (rim counterclockwise at `u`); `isRupert_axleDS_any` removes it by the
point reflection; `axleDS_fail` / `axleDS_fail'` are the hole-rule forms.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.Cell1AxleDS

open Minimality Minimality.HDNApex Minimality.H21 Minimality.T24.SAT

variable {x : Fin 7 → ℝ³}

/-- the rim `x5 x2 x1 x6 x4` -/
def rimA : ZMod 5 → Fin 7 := ![5, 2, 1, 6, 4]

/-- oblique coordinates at vertex `1` of all seven vertices -/
noncomputable def cf (x : Fin 7 → ℝ³) : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![oblX0 x 3, oblX2 x 3, oblX6 x 3],
    ![oblX0 x 4, oblX2 x 4, oblX6 x 4], ![oblX0 x 5, oblX2 x 5, oblX6 x 5], ![0, 0, 1]]

theorem hall (T : Type24 x) (v : Fin 7) :
    x v - x 1 = cf x v 0 • (x 0 - x 1) + cf x v 1 • (x 2 - x 1) + cf x v 2 • (x 6 - x 1) := by
  fin_cases v
  · simp [cf]
  · simp [cf]
  · simp [cf]
  · show x 3 - x 1 = oblX0 x 3 • _ + oblX2 x 3 • _ + oblX6 x 3 • _
    rw [T.rep 3]; abel
  · show x 4 - x 1 = oblX0 x 4 • _ + oblX2 x 4 • _ + oblX6 x 4 • _
    rw [T.rep 4]; abel
  · show x 5 - x 1 = oblX0 x 5 • _ + oblX2 x 5 • _ + oblX6 x 5 • _
    rw [T.rep 5]; abel
  · simp [cf]

theorem hu_coords (T : Type24 x) :
    x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
  rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hall T 5]
  simp only [cf, Matrix.cons_val]
  module

/-- every screen determinant at `u = x5 - x0` in the oblique coordinates -/
theorem det3_g (T : Type24 x) (i j k l : Fin 7) :
    det3 (x j - x i) (x l - x k) (x 5 - x 0) =
      ((cf x j 0 - cf x i 0) * ((cf x l 1 - cf x k 1) * oblX6 x 5 - (cf x l 2 - cf x k 2) * oblX2 x 5) -
        (cf x j 1 - cf x i 1) * ((cf x l 0 - cf x k 0) * oblX6 x 5 - (cf x l 2 - cf x k 2) * (oblX0 x 5 - 1)) +
        (cf x j 2 - cf x i 2) * ((cf x l 0 - cf x k 0) * oblX2 x 5 - (cf x l 1 - cf x k 1) * (oblX0 x 5 - 1))) *
        det24 x := by
  have hA : x j - x i = (cf x j 0 - cf x i 0) • (x 0 - x 1) + (cf x j 1 - cf x i 1) • (x 2 - x 1) +
      (cf x j 2 - cf x i 2) • (x 6 - x 1) := by
    rw [show x j - x i = (x j - x 1) - (x i - x 1) by abel, hall T j, hall T i]; module
  have hB : x l - x k = (cf x l 0 - cf x k 0) • (x 0 - x 1) + (cf x l 1 - cf x k 1) • (x 2 - x 1) +
      (cf x l 2 - cf x k 2) • (x 6 - x 1) := by
    rw [show x l - x k = (x l - x 1) - (x k - x 1) by abel, hall T l, hall T k]; module
  rw [hA, hB, hu_coords T, T24.M4.det3_frame]

/-- bilinear expansion in a 3-frame (copy of `Cell1Wire.inner_frame3_full`, which is not a module) -/
theorem ip3 (e0 e1 e2 : ℝ³) (u0 u1 u2 w0 w1 w2 : ℝ) :
    ⟪u0 • e0 + u1 • e1 + u2 • e2, w0 • e0 + w1 • e1 + w2 • e2⟫ =
      u0 * w0 * ⟪e0, e0⟫ + u1 * w1 * ⟪e1, e1⟫ + u2 * w2 * ⟪e2, e2⟫ +
      (u0 * w1 + u1 * w0) * ⟪e0, e1⟫ + (u0 * w2 + u2 * w0) * ⟪e0, e2⟫ +
      (u1 * w2 + u2 * w1) * ⟪e1, e2⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e0 e1, real_inner_comm e0 e2, real_inner_comm e1 e2]
  ring

/-- depth rows as linear forms in the frame Gram entries -/
theorem depth_lin (T : Type24 x) (i j : Fin 7) :
    ⟪x j - x i, x 5 - x 0⟫ =
      (cf x j 0 - cf x i 0) * (oblX0 x 5 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ +
      (cf x j 1 - cf x i 1) * oblX2 x 5 * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (cf x j 2 - cf x i 2) * oblX6 x 5 * ⟪x 6 - x 1, x 6 - x 1⟫ +
      ((cf x j 0 - cf x i 0) * oblX2 x 5 + (cf x j 1 - cf x i 1) * (oblX0 x 5 - 1)) * ⟪x 0 - x 1, x 2 - x 1⟫ +
      ((cf x j 0 - cf x i 0) * oblX6 x 5 + (cf x j 2 - cf x i 2) * (oblX0 x 5 - 1)) * ⟪x 0 - x 1, x 6 - x 1⟫ +
      ((cf x j 1 - cf x i 1) * oblX6 x 5 + (cf x j 2 - cf x i 2) * oblX2 x 5) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
  have hA : x j - x i = (cf x j 0 - cf x i 0) • (x 0 - x 1) + (cf x j 1 - cf x i 1) • (x 2 - x 1) +
      (cf x j 2 - cf x i 2) • (x 6 - x 1) := by
    rw [show x j - x i = (x j - x 1) - (x i - x 1) by abel, hall T j, hall T i]; module
  rw [hA, hu_coords T, ip3]

/-- a vertex strictly below both ends of an edge is not at the depth of its foot -/
theorem foot_below {zc zi zj A B : ℝ} (h1 : zc < zi) (h2 : zc < zj) (hA : 0 < A) (hAB : A < B) :
    B * zc ≠ (B - A) * zi + A * zj := by
  nlinarith [mul_pos (sub_pos.2 hAB) (sub_pos.2 h1), mul_pos hA (sub_pos.2 h2)]

theorem foot_above {zc zi zj A B : ℝ} (h1 : zi < zc) (h2 : zj < zc) (hA : 0 < A) (hAB : A < B) :
    B * zc ≠ (B - A) * zi + A * zj := by
  nlinarith [mul_pos (sub_pos.2 hAB) (sub_pos.2 h1), mul_pos hA (sub_pos.2 h2)]

theorem det3_zero_mid (a c : ℝ³) : det3 a 0 c = 0 := by simp only [det3_expand, PiLp.zero_apply]; ring

theorem det3_self (a c : ℝ³) : det3 a a c = 0 := by simp only [det3_expand]; ring

/-- the foot of `x4` on the line `x2 -> x1`: `B - A` is the screen inner product of `x4 - x1` and `x2 - x1` -/
theorem scr_foot (u P Q : ℝ³) (hu : u ≠ 0) :
    scr u (-Q) (-Q) - scr u (P - Q) (-Q) = (⟪P, Q⟫ * ⟪u, u⟫ - ⟪P, u⟫ * ⟪Q, u⟫) / ⟪u, u⟫ := by
  have huu : ⟪u, u⟫ ≠ 0 := (real_inner_self_pos.2 hu).ne'
  simp only [scr, inner_neg_left, inner_neg_right, inner_sub_left, neg_neg]
  field_simp
  ring

/-- **Lemma HA at the parallel pair** (edge `x2 -> x1`, apex `x4`): if the screen foot of `x4` lies strictly
inside the edge, the edge point there is not at the depth of `x4`.  Fails only on the equality stratum. -/
def FootOK (x : Fin 7 → ℝ³) : Prop :=
  0 < scr (x 5 - x 0) (x 4 - x 2) (x 1 - x 2) →
    scr (x 5 - x 0) (x 4 - x 2) (x 1 - x 2) < scr (x 5 - x 0) (x 1 - x 2) (x 1 - x 2) →
    scr (x 5 - x 0) (x 1 - x 2) (x 1 - x 2) * ⟪x 4, x 5 - x 0⟫ ≠
      (scr (x 5 - x 0) (x 1 - x 2) (x 1 - x 2) - scr (x 5 - x 0) (x 4 - x 2) (x 1 - x 2)) * ⟪x 2, x 5 - x 0⟫ +
        scr (x 5 - x 0) (x 4 - x 2) (x 1 - x 2) * ⟪x 1, x 5 - x 0⟫

/-- `FootOK` when the screen angle at `x1` between `x2` and `x4` is not acute (the foot is beyond `x1`). -/
theorem footOK_of_obtuse (hu : x 5 - x 0 ≠ 0)
    (h : ⟪x 4 - x 1, x 2 - x 1⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 4 - x 1, x 5 - x 0⟫ * ⟪x 2 - x 1, x 5 - x 0⟫) :
    FootOK x := by
  intro _ hAB
  exfalso
  rw [show x 1 - x 2 = -(x 2 - x 1) by abel, show x 4 - x 2 = (x 4 - x 1) - (x 2 - x 1) by abel] at hAB
  have k := scr_foot (x 5 - x 0) (x 4 - x 1) (x 2 - x 1) hu
  have huu : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 hu
  have : (⟪x 4 - x 1, x 2 - x 1⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ -
      ⟪x 4 - x 1, x 5 - x 0⟫ * ⟪x 2 - x 1, x 5 - x 0⟫) / ⟪x 5 - x 0, x 5 - x 0⟫ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) huu.le
  linarith

set_option maxHeartbeats 4000000 in
/-- **Theorem 8.10 at the axle view `x5 - x0`** (rim `5 2 1 6 4`, pair edge `2 -> 1` with apex `4`, middle `3`).
Shape rows: `d < 1`, `s < 1` (in the form `X6(3) X2(5) - X6(5) X2(3) < D45`), `R2`, `R3` (parallel pair),
`A2 ≠ 0`, `B2 ≠ 0` (no rim edge parallel to another: `5 -> 2` vs `6 -> 4`, `1 -> 6` vs `4 -> 5`; the sign picks the
antipodes); `ω5 > 0` (from `C̄`); depth chain `z1 < z6 < z4 < z5 < z2`; `FootOK` (Lemma HA at the pair). -/
theorem isRupert_axleDS (F : S0xFac 9 s0x_S24 x) (hdet : 0 < det24 x) (h5 : 0 < omega5 x)
    (hd : oblX0 x 5 < 1)
    (hs1 : oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3 < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5)
    (hR2 : oblX6 x 5 * (1 - oblX0 x 4) < oblX6 x 4 * (1 - oblX0 x 5))
    (hR3 : (1 - oblX0 x 5) * (1 - oblX6 x 4) < oblX0 x 4 * oblX6 x 5)
    (hA2 : oblX6 x 5 * (oblX0 x 4 + oblX2 x 4) + (1 - oblX6 x 4) * (oblX0 x 5 + oblX2 x 5 - 1) ≠ 0)
    (hB2 : oblX2 x 4 * (1 - oblX0 x 5) ≠ oblX2 x 5 * (1 - oblX0 x 4))
    (z61 : 0 < ⟪x 6 - x 1, x 5 - x 0⟫) (z46 : 0 < ⟪x 4 - x 6, x 5 - x 0⟫)
    (z54 : 0 < ⟪x 5 - x 4, x 5 - x 0⟫) (z25 : 0 < ⟪x 2 - x 5, x 5 - x 0⟫)
    (hfoot : FootOK x) :
    IsRupert (univ.image x) := by
  classical
  have T := T24.M4.type24OfFac F
  -- coordinates and signs
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hd0 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hd' : 0 < 1 - oblX0 x 5 := sub_pos.2 hd
  have hde : 0 < oblX0 x 5 + oblX2 x 5 - 1 := by
    have := h5; unfold omega5 at this; exact (div_pos_iff_of_pos_right hf).1 this
  -- facet 025: `P1 = f (1 - a - b) + c (d + e - 1) > 0`
  have hP1 : 0 < oblX6 x 5 * (1 - oblX0 x 4 - oblX2 x 4) + oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 - 1) := by
    have e4 := T24.M4.fac_eval F 2 4
    have e5 := T24.M4.fac_eval F 2 5
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e4 e5
    rw [F.zero 2 5 (by decide)] at e5
    have n4 := F.neg 2 4 (by decide)
    have n1 := F.neg 2 1 (by decide)
    have key : (-F.f 2 (x 1)) * (oblX6 x 5 * (1 - oblX0 x 4 - oblX2 x 4) +
        oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 - 1)) = -oblX6 x 5 * F.f 2 (x 4) := by
      linear_combination oblX6 x 5 * e4 - oblX6 x 4 * e5
    by_contra hn; push Not at hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (neg_pos.2 n1).le hn, mul_pos hf (neg_pos.2 n4)]
  -- facet 046: `P3 = e (a + c - 1) + b (1 - d - f) > 0`
  have hP3 : 0 < oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1) + oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5) := by
    have e4 := T24.M4.fac_eval F 4 4
    have e5 := T24.M4.fac_eval F 4 5
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4 e5
    rw [F.zero 4 4 (by decide)] at e4
    have n5 := F.neg 4 5 (by decide)
    have n1 := F.neg 4 1 (by decide)
    have key : (-F.f 4 (x 1)) * (oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1) +
        oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5)) = -oblX2 x 4 * F.f 4 (x 5) := by
      linear_combination oblX2 x 4 * e5 - oblX2 x 5 * e4
    by_contra hn; push Not at hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (neg_pos.2 n1).le hn, mul_pos hb (neg_pos.2 n5)]
  -- quad 0345: `D45 = c e - b f > 0`
  have hP4 : 0 < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5 := by
    have e4 := T24.M4.fac_eval F 3 4
    have e5 := T24.M4.fac_eval F 3 5
    rw [F.zero 3 0 (by decide)] at e4 e5
    rw [F.zero 3 4 (by decide)] at e4
    rw [F.zero 3 5 (by decide)] at e5
    have n1 := F.neg 3 1 (by decide)
    have n2 := F.neg 3 2 (by decide)
    have key : (-F.f 3 (x 2)) *
        (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) =
        (-F.f 3 (x 1)) * (oblX6 x 5 * (1 - oblX0 x 4 - oblX2 x 4) +
          oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 - 1)) := by
      linear_combination (-oblX6 x 5) * e4 + oblX6 x 4 * e5
    by_contra hn; push Not at hn
    nlinarith [mul_pos (neg_pos.2 n1) hP1, mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ -F.f 3 (x 2)) hn]
  -- Lemma M decomposition of `x3`
  obtain ⟨s, t, hs, -, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hdec1 : x 3 - x 1 = (1 - s - t) • (x 0 - x 1) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
    rw [show x 3 - x 1 = (x 0 - x 1) + (x 3 - x 0) by abel, hdec,
      show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel]
    module
  have hb3 : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
    simp only [oblX2]
    have hv : vol3 (x 0 - x 1) (x 3 - x 1) (x 6 - x 1) =
        s * vol3 (x 0 - x 1) (x 4 - x 1) (x 6 - x 1) + t * vol3 (x 0 - x 1) (x 5 - x 1) (x 6 - x 1) := by
      rw [hdec1]; simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hv]; ring
  have hc3 : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
    simp only [oblX6]
    have hv : vol3 (x 0 - x 1) (x 2 - x 1) (x 3 - x 1) =
        s * vol3 (x 0 - x 1) (x 2 - x 1) (x 4 - x 1) + t * vol3 (x 0 - x 1) (x 2 - x 1) (x 5 - x 1) := by
      rw [hdec1]; simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hv]; ring
  have hs1' : s < 1 := by
    have hid : oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3 =
        s * (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) := by rw [hb3, hc3]; ring
    rw [hid] at hs1
    by_contra hn; push Not at hn
    nlinarith
  -- products
  have m1 := mul_pos ha hf
  have m2 := mul_pos hc hd'
  have m3 := mul_pos ha he
  have m4 := mul_pos hb hd'
  -- screen determinants (rim p = x5 x2 x1 x6 x4)
  have D := det3_g T
  have pos : ∀ {P : ℝ}, 0 < P → 0 < P * det24 x := fun h => mul_pos h hdet
  have lt : ∀ {P Q : ℝ}, P < Q → P * det24 x < Q * det24 x := fun h => mul_lt_mul_of_pos_right h hdet
  -- hcyc facts
  have c01 : 0 < det3 (x 2 - x 5) (x 1 - x 5) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c02 : 0 < det3 (x 2 - x 5) (x 6 - x 5) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c03 : 0 < det3 (x 2 - x 5) (x 4 - x 5) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c11 : 0 < det3 (x 1 - x 2) (x 6 - x 2) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c12 : 0 < det3 (x 1 - x 2) (x 4 - x 2) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c13 : 0 < det3 (x 1 - x 2) (x 5 - x 2) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c21 : 0 < det3 (x 6 - x 1) (x 4 - x 1) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c22 : 0 < det3 (x 6 - x 1) (x 5 - x 1) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c23 : 0 < det3 (x 6 - x 1) (x 2 - x 1) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c31 : 0 < det3 (x 4 - x 6) (x 5 - x 6) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c32 : 0 < det3 (x 4 - x 6) (x 2 - x 6) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c33 : 0 < det3 (x 4 - x 6) (x 1 - x 6) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c41 : 0 < det3 (x 5 - x 4) (x 2 - x 4) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c42 : 0 < det3 (x 5 - x 4) (x 1 - x 4) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have c43 : 0 < det3 (x 5 - x 4) (x 6 - x 4) (x 5 - x 0) := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply pos; linarith
  have hu : x 5 - x 0 ≠ 0 := sub_ne_zero.2 (fun h => absurd (T.inj h) (by decide))
  have q0 : det3 (x 1 - x 2) (x 5 - x 4) (x 5 - x 0) < 0 := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply mul_neg_of_neg_of_pos _ hdet; linarith
  have q1 : det3 (x 1 - x 2) (x 2 - x 4) (x 5 - x 0) < 0 := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply mul_neg_of_neg_of_pos _ hdet; linarith
  have q2 : det3 (x 1 - x 2) (x 1 - x 4) (x 5 - x 0) < 0 := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply mul_neg_of_neg_of_pos _ hdet; linarith
  have q3 : det3 (x 1 - x 2) (x 6 - x 4) (x 5 - x 0) < 0 := by
    rw [D]; simp only [cf, Matrix.cons_val]; apply mul_neg_of_neg_of_pos _ hdet; linarith
  have y1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫ := by rw [inner_sub_left] at z61; linarith
  have y2 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫ := by rw [inner_sub_left] at z46; linarith
  have y3 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ := by rw [inner_sub_left] at z54; linarith
  have y4 : ⟪x 5, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ := by rw [inner_sub_left] at z25; linarith
  have r5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have hcyc : ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
      0 < det3 (x (rimA (i + 1)) - x (rimA i)) (x (rimA j) - x (rimA i)) (x 5 - x 0) := by
    intro i j h1 h2
    rcases r5 i with rfl | rfl | rfl | rfl | rfl <;> rcases r5 j with rfl | rfl | rfl | rfl | rfl
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim
    · exact c01
    · exact c02
    · exact c03
    · exact c13
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim
    · exact c11
    · exact c12
    · exact c22
    · exact c23
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim
    · exact c21
    · exact c31
    · exact c32
    · exact c33
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim
    · exact (h2 rfl).elim
    · exact c41
    · exact c42
    · exact c43
    · exact (h1 rfl).elim
  have hpp : ParPairAt (fun i => x (rimA i)) (x 5 - x 0) 1 4 := by
    intro j hj
    rcases r5 j with rfl | rfl | rfl | rfl | rfl
    · exact mul_neg_of_neg_of_pos q0 c12
    · exact mul_neg_of_neg_of_pos q1 c12
    · exact mul_neg_of_neg_of_pos q2 c12
    · exact mul_neg_of_neg_of_pos q3 c12
    · exact (hj rfl).elim
  have hv : ((1 : ZMod 5) - 4).val = 2 := by decide
  have hdsz : DepthSepZ (fun i => ⟪x (rimA i), x 5 - x 0⟫) 1 4 := by
    refine Or.inl ⟨fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
    · rw [hv] at h2
      interval_cases s
      · show ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith
      · show ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫; linarith
    · rw [hv] at h1
      interval_cases s
      · show ⟪x 1, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫; linarith
      · show ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫; linarith
  have hinj : Function.Injective (fun i => ⟪x (rimA i), x 5 - x 0⟫) := by
    intro i j h
    rcases r5 i with rfl | rfl | rfl | rfl | rfl <;> rcases r5 j with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; change ⟪x 5, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 5, x 5 - x 0⟫ = ⟪x 1, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 5, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 5, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ at h; linarith
    · rfl
    · exfalso; change ⟪x 2, x 5 - x 0⟫ = ⟪x 1, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 2, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 2, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 1, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 1, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫ at h; linarith
    · rfl
    · exfalso; change ⟪x 1, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 1, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 6, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 6, x 5 - x 0⟫ = ⟪x 1, x 5 - x 0⟫ at h; linarith
    · rfl
    · exfalso; change ⟪x 6, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 4, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 4, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 4, x 5 - x 0⟫ = ⟪x 1, x 5 - x 0⟫ at h; linarith
    · exfalso; change ⟪x 4, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ at h; linarith
    · rfl
  have huu : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 hu
  have hnd : NoHDNRim (fun i => x (rimA i)) (x 5 - x 0) := by
    rcases lt_or_gt_of_ne hA2 with hA | hA <;> rcases lt_or_gt_of_ne hB2 with hB | hB
    · -- antipodes [4, 4, 0, 0, 2]
      have b02 : det3 (x 2 - x 5) (x 1 - x 5) (x 5 - x 0) < det3 (x 2 - x 5) (x 4 - x 5) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b03 : det3 (x 2 - x 5) (x 6 - x 5) (x 5 - x 0) < det3 (x 2 - x 5) (x 4 - x 5) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b10 : det3 (x 1 - x 2) (x 5 - x 2) (x 5 - x 0) < det3 (x 1 - x 2) (x 4 - x 2) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b13 : det3 (x 1 - x 2) (x 6 - x 2) (x 5 - x 0) < det3 (x 1 - x 2) (x 4 - x 2) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b21 : det3 (x 6 - x 1) (x 2 - x 1) (x 5 - x 0) < det3 (x 6 - x 1) (x 5 - x 1) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b24 : det3 (x 6 - x 1) (x 4 - x 1) (x 5 - x 0) < det3 (x 6 - x 1) (x 5 - x 1) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b31 : det3 (x 4 - x 6) (x 2 - x 6) (x 5 - x 0) < det3 (x 4 - x 6) (x 5 - x 6) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b32 : det3 (x 4 - x 6) (x 1 - x 6) (x 5 - x 0) < det3 (x 4 - x 6) (x 5 - x 6) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b41 : det3 (x 5 - x 4) (x 2 - x 4) (x 5 - x 0) < det3 (x 5 - x 4) (x 1 - x 4) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b43 : det3 (x 5 - x 4) (x 6 - x 4) (x 5 - x 0) < det3 (x 5 - x 4) (x 1 - x 4) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have hanti : ∀ i l : ZMod 5, l ≠ (![4, 4, 0, 0, 2] : ZMod 5 → ZMod 5) i →
          det3 (x (rimA (i + 1)) - x (rimA i)) (x (rimA l) - x (rimA i)) (x 5 - x 0) <
            det3 (x (rimA (i + 1)) - x (rimA i)) (x (rimA ((![4, 4, 0, 0, 2] : ZMod 5 → ZMod 5) i)) - x (rimA i)) (x 5 - x 0) := by
        intro i l hl
        rcases r5 i with rfl | rfl | rfl | rfl | rfl <;> rcases r5 l with rfl | rfl | rfl | rfl | rfl
        · show det3 (x 2 - x 5) (x 5 - x 5) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c03
        · show det3 (x 2 - x 5) (x 2 - x 5) (x 5 - x 0) < _
          rw [det3_self]; exact c03
        · exact b02
        · exact b03
        · exact (hl rfl).elim
        · exact b10
        · show det3 (x 1 - x 2) (x 2 - x 2) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c12
        · show det3 (x 1 - x 2) (x 1 - x 2) (x 5 - x 0) < _
          rw [det3_self]; exact c12
        · exact b13
        · exact (hl rfl).elim
        · exact (hl rfl).elim
        · exact b21
        · show det3 (x 6 - x 1) (x 1 - x 1) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c22
        · show det3 (x 6 - x 1) (x 6 - x 1) (x 5 - x 0) < _
          rw [det3_self]; exact c22
        · exact b24
        · exact (hl rfl).elim
        · exact b31
        · exact b32
        · show det3 (x 4 - x 6) (x 6 - x 6) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c31
        · show det3 (x 4 - x 6) (x 4 - x 6) (x 5 - x 0) < _
          rw [det3_self]; exact c31
        · show det3 (x 5 - x 4) (x 5 - x 4) (x 5 - x 0) < _
          rw [det3_self]; exact c42
        · exact b41
        · exact (hl rfl).elim
        · exact b43
        · show det3 (x 5 - x 4) (x 4 - x 4) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c42
      refine HDNRim.noHDNRim_of_anti (by norm_num) hcyc hinj _ hanti ?_
      intro i
      rcases r5 i with rfl | rfl | rfl | rfl | rfl
      · exact fun hA hAB => foot_below (by show ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) (by show ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫; linarith) hA hAB
      · exact hfoot
      · exact fun hA hAB => foot_above (by show ⟪x 1, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) hA hAB
      · exact fun hA hAB => foot_above (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) (by show ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) hA hAB
      · exact fun hA hAB => foot_below (by show ⟪x 1, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫; linarith) (by show ⟪x 1, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) hA hAB
    · -- antipodes [4, 4, 4, 0, 3]
      have b02 : det3 (x 2 - x 5) (x 1 - x 5) (x 5 - x 0) < det3 (x 2 - x 5) (x 4 - x 5) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b03 : det3 (x 2 - x 5) (x 6 - x 5) (x 5 - x 0) < det3 (x 2 - x 5) (x 4 - x 5) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b10 : det3 (x 1 - x 2) (x 5 - x 2) (x 5 - x 0) < det3 (x 1 - x 2) (x 4 - x 2) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b13 : det3 (x 1 - x 2) (x 6 - x 2) (x 5 - x 0) < det3 (x 1 - x 2) (x 4 - x 2) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b20 : det3 (x 6 - x 1) (x 5 - x 1) (x 5 - x 0) < det3 (x 6 - x 1) (x 4 - x 1) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b21 : det3 (x 6 - x 1) (x 2 - x 1) (x 5 - x 0) < det3 (x 6 - x 1) (x 4 - x 1) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b31 : det3 (x 4 - x 6) (x 2 - x 6) (x 5 - x 0) < det3 (x 4 - x 6) (x 5 - x 6) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b32 : det3 (x 4 - x 6) (x 1 - x 6) (x 5 - x 0) < det3 (x 4 - x 6) (x 5 - x 6) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b41 : det3 (x 5 - x 4) (x 2 - x 4) (x 5 - x 0) < det3 (x 5 - x 4) (x 6 - x 4) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b42 : det3 (x 5 - x 4) (x 1 - x 4) (x 5 - x 0) < det3 (x 5 - x 4) (x 6 - x 4) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have hanti : ∀ i l : ZMod 5, l ≠ (![4, 4, 4, 0, 3] : ZMod 5 → ZMod 5) i →
          det3 (x (rimA (i + 1)) - x (rimA i)) (x (rimA l) - x (rimA i)) (x 5 - x 0) <
            det3 (x (rimA (i + 1)) - x (rimA i)) (x (rimA ((![4, 4, 4, 0, 3] : ZMod 5 → ZMod 5) i)) - x (rimA i)) (x 5 - x 0) := by
        intro i l hl
        rcases r5 i with rfl | rfl | rfl | rfl | rfl <;> rcases r5 l with rfl | rfl | rfl | rfl | rfl
        · show det3 (x 2 - x 5) (x 5 - x 5) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c03
        · show det3 (x 2 - x 5) (x 2 - x 5) (x 5 - x 0) < _
          rw [det3_self]; exact c03
        · exact b02
        · exact b03
        · exact (hl rfl).elim
        · exact b10
        · show det3 (x 1 - x 2) (x 2 - x 2) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c12
        · show det3 (x 1 - x 2) (x 1 - x 2) (x 5 - x 0) < _
          rw [det3_self]; exact c12
        · exact b13
        · exact (hl rfl).elim
        · exact b20
        · exact b21
        · show det3 (x 6 - x 1) (x 1 - x 1) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c21
        · show det3 (x 6 - x 1) (x 6 - x 1) (x 5 - x 0) < _
          rw [det3_self]; exact c21
        · exact (hl rfl).elim
        · exact (hl rfl).elim
        · exact b31
        · exact b32
        · show det3 (x 4 - x 6) (x 6 - x 6) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c31
        · show det3 (x 4 - x 6) (x 4 - x 6) (x 5 - x 0) < _
          rw [det3_self]; exact c31
        · show det3 (x 5 - x 4) (x 5 - x 4) (x 5 - x 0) < _
          rw [det3_self]; exact c43
        · exact b41
        · exact b42
        · exact (hl rfl).elim
        · show det3 (x 5 - x 4) (x 4 - x 4) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c43
      refine HDNRim.noHDNRim_of_anti (by norm_num) hcyc hinj _ hanti ?_
      intro i
      rcases r5 i with rfl | rfl | rfl | rfl | rfl
      · exact fun hA hAB => foot_below (by show ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) (by show ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫; linarith) hA hAB
      · exact hfoot
      · exact fun hA hAB => foot_above (by show ⟪x 1, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫; linarith) (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫; linarith) hA hAB
      · exact fun hA hAB => foot_above (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) (by show ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) hA hAB
      · exact fun hA hAB => foot_below (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫; linarith) (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) hA hAB
    · -- antipodes [3, 4, 0, 1, 2]
      have b02 : det3 (x 2 - x 5) (x 1 - x 5) (x 5 - x 0) < det3 (x 2 - x 5) (x 6 - x 5) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b04 : det3 (x 2 - x 5) (x 4 - x 5) (x 5 - x 0) < det3 (x 2 - x 5) (x 6 - x 5) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b10 : det3 (x 1 - x 2) (x 5 - x 2) (x 5 - x 0) < det3 (x 1 - x 2) (x 4 - x 2) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b13 : det3 (x 1 - x 2) (x 6 - x 2) (x 5 - x 0) < det3 (x 1 - x 2) (x 4 - x 2) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b21 : det3 (x 6 - x 1) (x 2 - x 1) (x 5 - x 0) < det3 (x 6 - x 1) (x 5 - x 1) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b24 : det3 (x 6 - x 1) (x 4 - x 1) (x 5 - x 0) < det3 (x 6 - x 1) (x 5 - x 1) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b30 : det3 (x 4 - x 6) (x 5 - x 6) (x 5 - x 0) < det3 (x 4 - x 6) (x 2 - x 6) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b32 : det3 (x 4 - x 6) (x 1 - x 6) (x 5 - x 0) < det3 (x 4 - x 6) (x 2 - x 6) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b41 : det3 (x 5 - x 4) (x 2 - x 4) (x 5 - x 0) < det3 (x 5 - x 4) (x 1 - x 4) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b43 : det3 (x 5 - x 4) (x 6 - x 4) (x 5 - x 0) < det3 (x 5 - x 4) (x 1 - x 4) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have hanti : ∀ i l : ZMod 5, l ≠ (![3, 4, 0, 1, 2] : ZMod 5 → ZMod 5) i →
          det3 (x (rimA (i + 1)) - x (rimA i)) (x (rimA l) - x (rimA i)) (x 5 - x 0) <
            det3 (x (rimA (i + 1)) - x (rimA i)) (x (rimA ((![3, 4, 0, 1, 2] : ZMod 5 → ZMod 5) i)) - x (rimA i)) (x 5 - x 0) := by
        intro i l hl
        rcases r5 i with rfl | rfl | rfl | rfl | rfl <;> rcases r5 l with rfl | rfl | rfl | rfl | rfl
        · show det3 (x 2 - x 5) (x 5 - x 5) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c02
        · show det3 (x 2 - x 5) (x 2 - x 5) (x 5 - x 0) < _
          rw [det3_self]; exact c02
        · exact b02
        · exact (hl rfl).elim
        · exact b04
        · exact b10
        · show det3 (x 1 - x 2) (x 2 - x 2) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c12
        · show det3 (x 1 - x 2) (x 1 - x 2) (x 5 - x 0) < _
          rw [det3_self]; exact c12
        · exact b13
        · exact (hl rfl).elim
        · exact (hl rfl).elim
        · exact b21
        · show det3 (x 6 - x 1) (x 1 - x 1) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c22
        · show det3 (x 6 - x 1) (x 6 - x 1) (x 5 - x 0) < _
          rw [det3_self]; exact c22
        · exact b24
        · exact b30
        · exact (hl rfl).elim
        · exact b32
        · show det3 (x 4 - x 6) (x 6 - x 6) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c32
        · show det3 (x 4 - x 6) (x 4 - x 6) (x 5 - x 0) < _
          rw [det3_self]; exact c32
        · show det3 (x 5 - x 4) (x 5 - x 4) (x 5 - x 0) < _
          rw [det3_self]; exact c42
        · exact b41
        · exact (hl rfl).elim
        · exact b43
        · show det3 (x 5 - x 4) (x 4 - x 4) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c42
      refine HDNRim.noHDNRim_of_anti (by norm_num) hcyc hinj _ hanti ?_
      intro i
      rcases r5 i with rfl | rfl | rfl | rfl | rfl
      · exact fun hA hAB => foot_below (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫; linarith) hA hAB
      · exact hfoot
      · exact fun hA hAB => foot_above (by show ⟪x 1, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) hA hAB
      · exact fun hA hAB => foot_above (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫; linarith) (by show ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫; linarith) hA hAB
      · exact fun hA hAB => foot_below (by show ⟪x 1, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫; linarith) (by show ⟪x 1, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) hA hAB
    · -- antipodes [3, 4, 4, 1, 3]
      have b02 : det3 (x 2 - x 5) (x 1 - x 5) (x 5 - x 0) < det3 (x 2 - x 5) (x 6 - x 5) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b04 : det3 (x 2 - x 5) (x 4 - x 5) (x 5 - x 0) < det3 (x 2 - x 5) (x 6 - x 5) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b10 : det3 (x 1 - x 2) (x 5 - x 2) (x 5 - x 0) < det3 (x 1 - x 2) (x 4 - x 2) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b13 : det3 (x 1 - x 2) (x 6 - x 2) (x 5 - x 0) < det3 (x 1 - x 2) (x 4 - x 2) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b20 : det3 (x 6 - x 1) (x 5 - x 1) (x 5 - x 0) < det3 (x 6 - x 1) (x 4 - x 1) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b21 : det3 (x 6 - x 1) (x 2 - x 1) (x 5 - x 0) < det3 (x 6 - x 1) (x 4 - x 1) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b30 : det3 (x 4 - x 6) (x 5 - x 6) (x 5 - x 0) < det3 (x 4 - x 6) (x 2 - x 6) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b32 : det3 (x 4 - x 6) (x 1 - x 6) (x 5 - x 0) < det3 (x 4 - x 6) (x 2 - x 6) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b41 : det3 (x 5 - x 4) (x 2 - x 4) (x 5 - x 0) < det3 (x 5 - x 4) (x 6 - x 4) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have b42 : det3 (x 5 - x 4) (x 1 - x 4) (x 5 - x 0) < det3 (x 5 - x 4) (x 6 - x 4) (x 5 - x 0) := by
        rw [D, D]; simp only [cf, Matrix.cons_val]; apply lt; linarith
      have hanti : ∀ i l : ZMod 5, l ≠ (![3, 4, 4, 1, 3] : ZMod 5 → ZMod 5) i →
          det3 (x (rimA (i + 1)) - x (rimA i)) (x (rimA l) - x (rimA i)) (x 5 - x 0) <
            det3 (x (rimA (i + 1)) - x (rimA i)) (x (rimA ((![3, 4, 4, 1, 3] : ZMod 5 → ZMod 5) i)) - x (rimA i)) (x 5 - x 0) := by
        intro i l hl
        rcases r5 i with rfl | rfl | rfl | rfl | rfl <;> rcases r5 l with rfl | rfl | rfl | rfl | rfl
        · show det3 (x 2 - x 5) (x 5 - x 5) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c02
        · show det3 (x 2 - x 5) (x 2 - x 5) (x 5 - x 0) < _
          rw [det3_self]; exact c02
        · exact b02
        · exact (hl rfl).elim
        · exact b04
        · exact b10
        · show det3 (x 1 - x 2) (x 2 - x 2) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c12
        · show det3 (x 1 - x 2) (x 1 - x 2) (x 5 - x 0) < _
          rw [det3_self]; exact c12
        · exact b13
        · exact (hl rfl).elim
        · exact b20
        · exact b21
        · show det3 (x 6 - x 1) (x 1 - x 1) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c21
        · show det3 (x 6 - x 1) (x 6 - x 1) (x 5 - x 0) < _
          rw [det3_self]; exact c21
        · exact (hl rfl).elim
        · exact b30
        · exact (hl rfl).elim
        · exact b32
        · show det3 (x 4 - x 6) (x 6 - x 6) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c32
        · show det3 (x 4 - x 6) (x 4 - x 6) (x 5 - x 0) < _
          rw [det3_self]; exact c32
        · show det3 (x 5 - x 4) (x 5 - x 4) (x 5 - x 0) < _
          rw [det3_self]; exact c43
        · exact b41
        · exact b42
        · exact (hl rfl).elim
        · show det3 (x 5 - x 4) (x 4 - x 4) (x 5 - x 0) < _
          rw [sub_self, det3_zero_mid]; exact c43
      refine HDNRim.noHDNRim_of_anti (by norm_num) hcyc hinj _ hanti ?_
      intro i
      rcases r5 i with rfl | rfl | rfl | rfl | rfl
      · exact fun hA hAB => foot_below (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫; linarith) hA hAB
      · exact hfoot
      · exact fun hA hAB => foot_above (by show ⟪x 1, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫; linarith) (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫; linarith) hA hAB
      · exact fun hA hAB => foot_above (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫; linarith) (by show ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫; linarith) hA hAB
      · exact fun hA hAB => foot_below (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫; linarith) (by show ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith) hA hAB
  have hw : x 0 = x (rimA 0) - (1:ℝ) • (x 5 - x 0) := by
    show x 0 = x 5 - (1:ℝ) • (x 5 - x 0); rw [one_smul]; abel
  have hpM : ∀ i, x (rimA i) ∉ ({x 3} : Finset ℝ³) := by
    intro i hi
    have h3 : rimA i = 3 := T.inj (Finset.mem_singleton.1 hi)
    clear hi; revert h3; revert i; decide
  have hrest : ∀ v ∈ univ.image x, v ∉ ({x 3} : Finset ℝ³) → v ≠ x 0 → (∀ j, v ≠ x (rimA j)) → ∀ i,
      0 < det3 (x (rimA (i + 1)) - x (rimA i)) (v - x (rimA i)) (x 5 - x 0) := by
    intro v hv hvM hvw hvp i
    exfalso
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
    have key : ∀ k : Fin 7, k = 3 ∨ k = 0 ∨ ∃ j, k = rimA j := by decide
    rcases key k with rfl | rfl | ⟨j, rfl⟩
    · exact hvM (Finset.mem_singleton_self _)
    · exact hvw rfl
    · exact hvp j rfl
  have hM : ∀ m ∈ ({x 3} : Finset ℝ³), EdgeMiddle (x 5 - x 0) (x (rimA 0)) (x 0) (x (rimA (0 + 1)))
      (x (rimA (0 - 1))) 1 m := by
    intro m hm
    rw [Finset.mem_singleton] at hm
    subst hm
    refine ⟨x (rimA 0), 1 - s, s + t - 1, Or.inl rfl, by linarith, by linarith, (sub_pos.2 hst).ne', Or.inr ?_⟩
    show x 3 = x 4 + (1 - s) • (x 5 - x 4) + (s + t - 1) • (x 5 - x 0)
    rw [show x 3 = x 0 + (x 3 - x 0) by abel, hdec]
    module
  exact isRupert_of_edgeView_depthSeparated_rim (univ.image x) {x 3} (x 5 - x 0) hu (k := 5) (by norm_num)
    (fun i => x (rimA i)) 0 (x 0) 1 (Finset.mem_image_of_mem x (Finset.mem_univ 0)) hw one_ne_zero
    (fun i => Finset.mem_image_of_mem x (Finset.mem_univ _)) hpM hcyc hrest (depthSepAt_of hpp hdsz) hnd hM

/-! ### Orientation-free form (`det24 x < 0` by the point reflection) and the failure rows -/

theorem nsn (a b : ℝ³) : -a - -b = -(a - b) := by abel

theorem vol3_neg (a b c : ℝ³) : vol3 (-a) (-b) (-c) = -vol3 a b c := by
  simp only [vol3, PiLp.neg_apply]; ring

theorem det24_neg (x : Fin 7 → ℝ³) : det24 (fun i => -x i) = -det24 x := by
  simp only [det24, nsn, vol3_neg]

theorem oblX0_neg (x : Fin 7 → ℝ³) (v : Fin 7) : oblX0 (fun i => -x i) v = oblX0 x v := by
  simp only [oblX0, det24_neg, nsn, vol3_neg, neg_div_neg_eq]

theorem oblX2_neg (x : Fin 7 → ℝ³) (v : Fin 7) : oblX2 (fun i => -x i) v = oblX2 x v := by
  simp only [oblX2, det24_neg, nsn, vol3_neg, neg_div_neg_eq]

theorem oblX6_neg (x : Fin 7 → ℝ³) (v : Fin 7) : oblX6 (fun i => -x i) v = oblX6 x v := by
  simp only [oblX6, det24_neg, nsn, vol3_neg, neg_div_neg_eq]

theorem omega5_neg (x : Fin 7 → ℝ³) : omega5 (fun i => -x i) = omega5 x := by
  simp only [omega5, oblX0_neg, oblX2_neg, oblX6_neg]

theorem scr_neg (u p q : ℝ³) : scr (-u) (-p) (-q) = scr u p q := by
  simp only [scr, inner_neg_left, inner_neg_right, neg_neg]

theorem footOK_neg (h : FootOK x) : FootOK (fun i => -x i) := by
  unfold FootOK at h ⊢
  simpa only [nsn, scr_neg, inner_neg_neg] using h

/-- **`isRupert_axleDS` without an orientation hypothesis.** -/
theorem isRupert_axleDS_any (F : S0xFac 9 s0x_S24 x) (h5 : 0 < omega5 x)
    (hd : oblX0 x 5 < 1)
    (hs1 : oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3 < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5)
    (hR2 : oblX6 x 5 * (1 - oblX0 x 4) < oblX6 x 4 * (1 - oblX0 x 5))
    (hR3 : (1 - oblX0 x 5) * (1 - oblX6 x 4) < oblX0 x 4 * oblX6 x 5)
    (hA2 : oblX6 x 5 * (oblX0 x 4 + oblX2 x 4) + (1 - oblX6 x 4) * (oblX0 x 5 + oblX2 x 5 - 1) ≠ 0)
    (hB2 : oblX2 x 4 * (1 - oblX0 x 5) ≠ oblX2 x 5 * (1 - oblX0 x 4))
    (z61 : 0 < ⟪x 6 - x 1, x 5 - x 0⟫) (z46 : 0 < ⟪x 4 - x 6, x 5 - x 0⟫)
    (z54 : 0 < ⟪x 5 - x 4, x 5 - x 0⟫) (z25 : 0 < ⟪x 2 - x 5, x 5 - x 0⟫)
    (hfoot : FootOK x) :
    IsRupert (univ.image x) := by
  rcases lt_or_gt_of_ne (T24.M4.type24OfFac F).det_ne with hn | hp
  · apply Frame.isRupert_neg
    have e : (univ.image x).image Neg.neg = univ.image (fun i => -x i) := by
      rw [Finset.image_image]; rfl
    rw [e]
    refine isRupert_axleDS (T24.A1.facNeg F) (by rw [det24_neg]; linarith) (by rwa [omega5_neg])
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (footOK_neg hfoot)
    all_goals simpa only [oblX0_neg, oblX2_neg, oblX6_neg, nsn, inner_neg_neg]
  · exact isRupert_axleDS F hp h5 hd hs1 hR2 hR3 hA2 hB2 z61 z46 z54 z25 hfoot

/-- **`axleDS_fail`.**  In the hole (`HoleLeaf` gives `ω5 > 0`), with `d = X0(5) < 1` and `s < 1`, a non-Rupert
point fails one of nine rows: two parallel-pair rows (G-free), two edge-parallelism equalities (G-free),
four depth rows (linear in G), or the parallel-pair foot equality `¬ FootOK`. -/
theorem axleDS_fail (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hR : ¬ IsRupert (univ.image x))
    (hd : oblX0 x 5 < 1)
    (hs1 : oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3 < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) :
    oblX6 x 4 * (1 - oblX0 x 5) ≤ oblX6 x 5 * (1 - oblX0 x 4) ∨
    oblX0 x 4 * oblX6 x 5 ≤ (1 - oblX0 x 5) * (1 - oblX6 x 4) ∨
    oblX6 x 5 * (oblX0 x 4 + oblX2 x 4) + (1 - oblX6 x 4) * (oblX0 x 5 + oblX2 x 5 - 1) = 0 ∨
    oblX2 x 4 * (1 - oblX0 x 5) = oblX2 x 5 * (1 - oblX0 x 4) ∨
    ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 4 - x 6, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 5 - x 4, x 5 - x 0⟫ ≤ 0 ∨
    ⟪x 2 - x 5, x 5 - x 0⟫ ≤ 0 ∨ ¬ FootOK x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r2, r3, a2, b2, y1, y2, y3, y4, hf⟩ := hcon
  exact hR (isRupert_axleDS_any F h.1.2.2.1 hd hs1 r2 r3 a2 b2 y1 y2 y3 y4 hf)

/-- `axleDS_fail` with the foot row in closed form: the last row becomes "the screen angle at `x1` between
`x2` and `x4` is acute" (quadratic in the Gram entries; a superset of `¬ FootOK`). -/
theorem axleDS_fail' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hR : ¬ IsRupert (univ.image x))
    (hd : oblX0 x 5 < 1)
    (hs1 : oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3 < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) :
    oblX6 x 4 * (1 - oblX0 x 5) ≤ oblX6 x 5 * (1 - oblX0 x 4) ∨
    oblX0 x 4 * oblX6 x 5 ≤ (1 - oblX0 x 5) * (1 - oblX6 x 4) ∨
    oblX6 x 5 * (oblX0 x 4 + oblX2 x 4) + (1 - oblX6 x 4) * (oblX0 x 5 + oblX2 x 5 - 1) = 0 ∨
    oblX2 x 4 * (1 - oblX0 x 5) = oblX2 x 5 * (1 - oblX0 x 4) ∨
    ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 4 - x 6, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 5 - x 4, x 5 - x 0⟫ ≤ 0 ∨
    ⟪x 2 - x 5, x 5 - x 0⟫ ≤ 0 ∨
    ⟪x 4 - x 1, x 5 - x 0⟫ * ⟪x 2 - x 1, x 5 - x 0⟫ < ⟪x 4 - x 1, x 2 - x 1⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ := by
  have hu : x 5 - x 0 ≠ 0 := sub_ne_zero.2 (fun e => absurd ((T24.M4.type24OfFac F).inj e) (by decide))
  rcases axleDS_fail F h hR hd hs1 with r | r | r | r | r | r | r | r | r
  all_goals first
    | exact Or.inl r
    | exact Or.inr (Or.inl r)
    | exact Or.inr (Or.inr (Or.inl r))
    | exact Or.inr (Or.inr (Or.inr (Or.inl r)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r)))))))
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))
       by_contra hn; push Not at hn; exact r (footOK_of_obtuse hu hn))

end Minimality.Cell1AxleDS
