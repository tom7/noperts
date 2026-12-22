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

open Minimality Minimality.H21 Minimality.T24.SAT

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

theorem det3_zero_mid (a c : ℝ³) : det3 a 0 c = 0 := by simp only [det3_expand, PiLp.zero_apply]; ring

theorem det3_self (a c : ℝ³) : det3 a a c = 0 := by simp only [det3_expand]; ring

/-! ### Orientation-free form (`det24 x < 0` by the point reflection) and the failure rows -/

theorem nsn (a b : ℝ³) : -a - -b = -(a - b) := by abel

theorem vol3_neg (a b c : ℝ³) : vol3 (-a) (-b) (-c) = -vol3 a b c := by
  simp only [vol3, PiLp.neg_apply]; ring

theorem det24_neg (x : Fin 7 → ℝ³) : det24 (fun i => -x i) = -det24 x := by
  simp only [det24, nsn, vol3_neg]

theorem oblX0_neg (x : Fin 7 → ℝ³) (v : Fin 7) : oblX0 (fun i => -x i) v = oblX0 x v := by
  simp only [oblX0, det24_neg, nsn, vol3_neg, neg_div_neg_eq]

end Minimality.Cell1AxleDS
