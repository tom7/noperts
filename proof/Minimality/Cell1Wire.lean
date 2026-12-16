import Minimality.E9Lex
import Minimality.Cell1Leaves
import Minimality.Type24BeltCell
import Minimality.Type24HoleReduce
import Minimality.Type24TailCerts
import Minimality.Type24WallFoot126
import Minimality.Type24WallFoot
import Minimality.Type24CornerOpen


set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24

namespace Minimality.Cell1Wire

variable {x : Fin 7 → ℝ³}

/-! Frame Gram entries at vertex 1, axes `e0 = x0 - x1`, `e1 = x2 - x1`, `e2 = x6 - x1`,
OB1 sign convention `h_kl = -G_kl` (as in `Cell1Leaves`). -/
noncomputable def G00 (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 0 - x 1⟫
noncomputable def G11 (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 2 - x 1⟫
noncomputable def G22 (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 1, x 6 - x 1⟫
noncomputable def h01 (x : Fin 7 → ℝ³) : ℝ := -⟪x 0 - x 1, x 2 - x 1⟫
noncomputable def h02 (x : Fin 7 → ℝ³) : ℝ := -⟪x 0 - x 1, x 6 - x 1⟫
noncomputable def h12 (x : Fin 7 → ℝ³) : ℝ := -⟪x 2 - x 1, x 6 - x 1⟫

/-- Bilinear expansion in a 3-frame (pure algebra). -/
theorem inner_frame3_full (e0 e1 e2 : ℝ³) (u0 u1 u2 w0 w1 w2 : ℝ) :
    ⟪u0 • e0 + u1 • e1 + u2 • e2, w0 • e0 + w1 • e1 + w2 • e2⟫ =
      u0 * w0 * ⟪e0, e0⟫ + u1 * w1 * ⟪e1, e1⟫ + u2 * w2 * ⟪e2, e2⟫ +
      (u0 * w1 + u1 * w0) * ⟪e0, e1⟫ + (u0 * w2 + u2 * w0) * ⟪e0, e2⟫ +
      (u1 * w2 + u2 * w1) * ⟪e1, e2⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e0 e1, real_inner_comm e0 e2, real_inner_comm e1 e2]
  ring

/-- **Bridge.** A depth difference at a frame view `capView x w0 w1 w2 = w0 e0 + w1 e1 + w2 e2`, given the
frame coordinates `u` of `x i - x j`, is the explicit linear form in `(g, h)` used in `Cell1Leaves`. -/
theorem depth_of_coords {i j : Fin 7} {u0 u1 u2 : ℝ}
    (hu : x i - x j = u0 • (x 0 - x 1) + u1 • (x 2 - x 1) + u2 • (x 6 - x 1)) (w0 w1 w2 : ℝ) :
    ⟪x i - x j, capView x w0 w1 w2⟫ =
      u0 * w0 * G00 x + u1 * w1 * G11 x + u2 * w2 * G22 x - (u0 * w1 + u1 * w0) * h01 x
        - (u0 * w2 + u2 * w0) * h02 x - (u1 * w2 + u2 * w1) * h12 x := by
  rw [hu, capView, inner_frame3_full]
  simp only [G00, G11, G22, h01, h02, h12]
  ring

/-- Instance: row `F1a_64 = z6 - z4` at `b' = (1, o3, 0)`. -/
theorem row_F1a_64 (F : S0xFac 9 s0x_S24 x) :
    ⟪x 6 - x 4, capView x 1 (omega3 x) 0⟫ =
      -oblX0 x 4 * G00 x - oblX2 x 4 * omega3 x * G11 x
        + (oblX2 x 4 + oblX0 x 4 * omega3 x) * h01 x + (oblX6 x 4 - 1) * h02 x
        + (oblX6 x 4 - 1) * omega3 x * h12 x := by
  have T := T24.M4.type24OfFac F
  have hu : x 6 - x 4 = (-oblX0 x 4) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1)
      + (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [T.rep 4]; module
  rw [depth_of_coords hu]
  ring


/-- `f2(x0) - f2(x1) = -f2(x1)`, `f2(x2) - f2(x1) = -f2(x1)` (facet `025`). -/
theorem f2_bp (F : S0xFac 9 s0x_S24 x) (o : ℝ) :
    ⟪F.N 2, capView x 1 o 0⟫ = -(1 + o) * F.f 2 (x 1) := by
  rw [T24.Belt.inner_cap, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; ring

/-- **E9' failure (Cell-1 half `r < 1`).**  No lex cell + `ω3 > 0` + `ω3 ω4 > 1` + `X6(3) < 1`: at
`b' = capView x 1 ω3 0` the 4-rim `0-2-6-4` depths are a crown, branch 9'b (`z0, z6 ≥ z2, z4`) or
branch 9'a (`z0, z6 ≤ z2, z4`). -/
theorem e9p_fail (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h3 : 0 < omega3 x)
    (h34 : 1 < omega3 x * omega4 x) (hr : oblX6 x 3 < 1) :
    (⟪x 2, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 0, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 2, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 6, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 4, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 0, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 4, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 6, capView x 1 (omega3 x) 0⟫) ∨
    (⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 2, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 4, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 6, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 2, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 6, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 4, capView x 1 (omega3 x) 0⟫) := by
  have T := T24.M4.type24OfFac F
  set cv := capView x 1 (omega3 x) 0 with hcv
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr0 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have h1r : 0 < 1 - oblX6 x 3 := by linarith
  set t := oblX6 x 3 / (1 - oblX6 x 3) with ht_def
  have ht : 0 < t := div_pos hr0 h1r
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  -- the E9' base is a positive multiple of b'
  have key : (1 - oblX6 x 3) • ((x 3 - x 2) + t • (x 3 - x 6)) = oblX0 x 3 • cv := by
    have htr : (1 - oblX6 x 3) * t = oblX6 x 3 := by rw [ht_def]; field_simp
    rw [smul_add, smul_smul, htr, hcv, capView, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      hw, T.rep 3]
    module
  set κ := oblX0 x 3 / (1 - oblX6 x 3) with hκ
  have hκp : 0 < κ := div_pos hp h1r
  have hbv : (x 3 - x 2) + t • (x 3 - x 6) = κ • cv := by
    rw [hκ, div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ h1r.ne', one_smul]
  have sc : ∀ y : ℝ³, ⟪y, (x 3 - x 2) + t • (x 3 - x 6)⟫ = κ * ⟪y, cv⟫ := fun y => by
    rw [hbv, real_inner_smul_right]
  have le_iff : ∀ i j : Fin 7, ⟪x i, (x 3 - x 2) + t • (x 3 - x 6)⟫ ≤ ⟪x j, (x 3 - x 2) + t • (x 3 - x 6)⟫ ↔
      ⟪x i, cv⟫ ≤ ⟪x j, cv⟫ := fun i j => by
    rw [sc, sc]; exact mul_le_mul_iff_of_pos_left hκp
  -- facet signs at b'
  have n0 : ⟪F.N 0, (x 3 - x 2) + t • (x 3 - x 6)⟫ = 0 := by
    rw [sc, hcv, T24.Belt.inner_cap, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
      F.zero 0 2 (by decide)]; ring
  have n1 : ⟪F.N 1, (x 3 - x 2) + t • (x 3 - x 6)⟫ < 0 := by
    rw [sc, hcv, T24.Belt.inner_cap, F.zero 1 0 (by decide), F.zero 1 1 (by decide),
      F.zero 1 6 (by decide)]
    have := F.neg 1 2 (by decide)
    have : omega3 x * F.f 1 (x 2) < 0 := mul_neg_of_pos_of_neg h3 this
    nlinarith
  have n4 : ⟪F.N 4, (x 3 - x 2) + t • (x 3 - x 6)⟫ < 0 := by
    rw [sc, hcv, T24.Belt.inner_cap, F.zero 4 0 (by decide), F.zero 4 6 (by decide), WallFoot126.f4_rel F]
    have := F.neg 4 1 (by decide)
    have : 0 < (omega3 x * omega4 x - 1) * -F.f 4 (x 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  have n2 : 0 < ⟪F.N 2, (x 3 - x 2) + t • (x 3 - x 6)⟫ := by
    rw [sc, hcv, f2_bp]
    have := F.neg 2 1 (by decide)
    have : 0 < (1 + omega3 x) * -F.f 2 (x 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  by_contra hcon
  simp only [not_or] at hcon
  refine hL (E9Lex.lexAny_of_e9_mirror F t ht _ rfl n0 n1 n4 n2 ?_ ?_)
  · simp only [le_iff]; exact hcon.1
  · simp only [le_iff]; exact hcon.2

/-- The frame Gram form is positive definite (nondegenerate frame). -/
theorem pd_Q (F : S0xFac 9 s0x_S24 x) (u v w : ℝ) (h : ¬(u = 0 ∧ v = 0 ∧ w = 0)) :
    0 < Cell1Leaves.Q (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) u v w := by
  have hE := T24.TailCerts.frameE_det_ne_of_fac F
  have hne : (![u, v, w] : Fin 3 → ℝ) ≠ 0 := by
    intro h0; apply h
    exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1, by simpa using congrFun h0 2⟩
  have := CoverOB1.frameGram_quad x 1 0 2 6 hE _ hne
  simp only [Fin.sum_univ_three, CoverOB1.frameGram, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
  simp only [Cell1Leaves.Q, G00, G11, G22, h01, h02, h12]
  rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1),
    real_inner_comm (x 2 - x 1) (x 6 - x 1)] at this
  nlinarith [this]

/-- **Cell 1, rule E9': branch 9'a is forced** (9'b is impossible by `Cell1Leaves.not_9pb`).  Rows in the
explicit Cell1Leaves form (`F1a`, `F1a'`, `-F1a_b`, `-F1a_64` of A491). -/
theorem cell1_9pa (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hC : T24.CbarIn x)
    (hL : ¬ Gen.LexAny F) (hr : oblX6 x 3 < 1) :
    let a := oblX0 x 4; let b := oblX2 x 4; let c := oblX6 x 4; let o3 := omega3 x
    0 ≤ -G00 x + o3 * G11 x + (o3 - 1) * h01 x ∧
    0 ≤ (a - 1) * G00 x + b * o3 * G11 x + ((1 - a) * o3 - b) * h01 x - c * h02 x - c * o3 * h12 x ∧
    0 ≤ o3 * G11 x - h01 x + h02 x + o3 * h12 x ∧
    0 ≤ a * G00 x + b * o3 * G11 x - (b + a * o3) * h01 x - (c - 1) * h02 x - (c - 1) * o3 * h12 x := by
  intro a b c o3
  have T := T24.M4.type24OfFac F
  have h3 : 0 < omega3 x := hC.1
  have h34 : 1 < omega3 x * omega4 x := omega_prod_gt_one hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  -- rows at b' via the bridge
  have r20 : ⟪x 2 - x 0, capView x 1 (omega3 x) 0⟫ = -G00 x + o3 * G11 x + (o3 - 1) * h01 x := by
    rw [depth_of_coords (u0 := -1) (u1 := 1) (u2 := 0) (by module)]; ring
  have r40 : ⟪x 4 - x 0, capView x 1 (omega3 x) 0⟫ =
      (a - 1) * G00 x + b * o3 * G11 x + ((1 - a) * o3 - b) * h01 x - c * h02 x - c * o3 * h12 x := by
    rw [depth_of_coords (u0 := a - 1) (u1 := b) (u2 := c) (by rw [T.rep 4]; module)]; ring
  have r26 : ⟪x 2 - x 6, capView x 1 (omega3 x) 0⟫ = o3 * G11 x - h01 x + h02 x + o3 * h12 x := by
    rw [depth_of_coords (u0 := 0) (u1 := 1) (u2 := -1) (by module)]; ring
  have r46 : ⟪x 4 - x 6, capView x 1 (omega3 x) 0⟫ =
      a * G00 x + b * o3 * G11 x - (b + a * o3) * h01 x - (c - 1) * h02 x - (c - 1) * o3 * h12 x := by
    rw [depth_of_coords (u0 := a) (u1 := b) (u2 := c - 1) (by rw [T.rep 4]; module)]; ring
  rcases e9p_fail F hL h3 h34 hr with ⟨-, h26, -, h46⟩ | ⟨h02', h04, h62, h64⟩
  · -- branch 9'b: contradiction
    exfalso
    have ha : 0 < a := T.X0_pos (v := 4) (by decide)
    have hb0 : 0 < b := T.X2_pos (v := 4) (by decide)
    have hw4 : omega4 x * b = a + c - 1 := by
      show omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1
      unfold omega4; exact div_mul_cancel₀ _ hb0.ne'
    have hch : b < o3 * (a + c - 1) := by
      rw [← hw4]; nlinarith
    have h236 : b + c - 1 < a * o3 := by
      have ev := T24.M4.fac_eval F 7 4
      rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), T24.Belt.f7_rel F] at ev
      have := F.neg 7 4 (by decide)
      have := F.neg 7 1 (by decide)
      have e : F.f 7 (x 4) = F.f 7 (x 1) * (1 + a * o3 - b - c) := by rw [ev]; ring
      nlinarith
    have hbo : b < a * o3 := Cell1Leaves.ao3_gt_b a b c o3 h3 hch h236
    have hh02 : 0 ≤ h02 x := by simp only [h02]; linarith [hO.2.1]
    have hh12 : 0 ≤ h12 x := by simp only [h12]; linarith [hO.2.2]
    refine Cell1Leaves.not_9pb a b c o3 _ _ _ _ _ _ ha h3.le hbo h236 hh02 hh12 (pd_Q F) ⟨?_, ?_⟩
    · have : 0 ≤ ⟪x 6 - x 4, capView x 1 (omega3 x) 0⟫ := by rw [inner_sub_left]; linarith
      rw [row_F1a_64 F] at this; linarith
    · have : 0 ≤ ⟪x 6 - x 2, capView x 1 (omega3 x) 0⟫ := by rw [inner_sub_left]; linarith
      rw [depth_of_coords (u0 := 0) (u1 := -1) (u2 := 1) (by module)] at this; linarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← r20, inner_sub_left]; linarith
    · rw [← r40, inner_sub_left]; linarith
    · rw [← r26, inner_sub_left]; linarith
    · rw [← r46, inner_sub_left]; linarith

/-- `F2a = z6 - z3` at `u = x2 - x0` and `F2b = z2 - z3` at `u' = x6 - x0` (the 5b / 5'b rows of L3a). -/
theorem row_F2a (F : S0xFac 9 s0x_S24 x) :
    let p := oblX0 x 3; let q := oblX2 x 3; let r := oblX6 x 3
    ⟪x 6 - x 3, capView x (-1) 1 0⟫ =
      p * G00 x - q * G11 x + (p - q) * h01 x + (1 - r) * h02 x + (r - 1) * h12 x := by
  intro p q r
  have T := T24.M4.type24OfFac F
  rw [depth_of_coords (u0 := -p) (u1 := -q) (u2 := 1 - r) (by rw [T.rep 3]; module)]; ring

theorem row_F2b (F : S0xFac 9 s0x_S24 x) :
    let p := oblX0 x 3; let q := oblX2 x 3; let r := oblX6 x 3
    ⟪x 2 - x 3, capView x (-1) 0 1⟫ =
      p * G00 x - r * G22 x + (1 - q) * h01 x + (p - r) * h02 x + (q - 1) * h12 x := by
  intro p q r
  have T := T24.M4.type24OfFac F
  rw [depth_of_coords (u0 := -p) (u1 := 1 - q) (u2 := -r) (by rw [T.rep 3]; module)]; ring

theorem capView_x20 : capView x (-1) 1 0 = x 2 - x 0 := by rw [capView]; module
theorem capView_x60 : capView x (-1) 0 1 = x 6 - x 0 := by rw [capView]; module



/-- **E9 failure (Cell-1 half `q < 1`)**, mirror of `e9p_fail` at `b = capView x 1 0 ω3`:
the 4-rim `0-2-6-5` depths are a crown, branch 9b (`z6, z5 ≤ z0, z2`) or branch 9a
(`z0, z2 ≤ z6, z5`). -/
theorem e9_fail (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h3 : 0 < omega3 x)
    (h35 : 1 < omega3 x * omega5 x) (hq : oblX2 x 3 < 1) :
    (⟪x 6, capView x 1 0 (omega3 x)⟫ ≤ ⟪x 0, capView x 1 0 (omega3 x)⟫ ∧
      ⟪x 6, capView x 1 0 (omega3 x)⟫ ≤ ⟪x 2, capView x 1 0 (omega3 x)⟫ ∧
      ⟪x 5, capView x 1 0 (omega3 x)⟫ ≤ ⟪x 0, capView x 1 0 (omega3 x)⟫ ∧
      ⟪x 5, capView x 1 0 (omega3 x)⟫ ≤ ⟪x 2, capView x 1 0 (omega3 x)⟫) ∨
    (⟪x 0, capView x 1 0 (omega3 x)⟫ ≤ ⟪x 6, capView x 1 0 (omega3 x)⟫ ∧
      ⟪x 0, capView x 1 0 (omega3 x)⟫ ≤ ⟪x 5, capView x 1 0 (omega3 x)⟫ ∧
      ⟪x 2, capView x 1 0 (omega3 x)⟫ ≤ ⟪x 6, capView x 1 0 (omega3 x)⟫ ∧
      ⟪x 2, capView x 1 0 (omega3 x)⟫ ≤ ⟪x 5, capView x 1 0 (omega3 x)⟫) := by
  have T := T24.M4.type24OfFac F
  set cv := capView x 1 0 (omega3 x) with hcv
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have h1q : 0 < 1 - oblX2 x 3 := by linarith
  set t := oblX2 x 3 / (1 - oblX2 x 3) with ht_def
  have ht : 0 < t := div_pos hq0 h1q
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have key : (1 - oblX2 x 3) • ((x 3 - x 6) + t • (x 3 - x 2)) = oblX0 x 3 • cv := by
    have htr : (1 - oblX2 x 3) * t = oblX2 x 3 := by rw [ht_def]; field_simp
    rw [smul_add, smul_smul, htr, hcv, capView, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      hw, T.rep 3]
    module
  set κ := oblX0 x 3 / (1 - oblX2 x 3) with hκ
  have hκp : 0 < κ := div_pos hp h1q
  have hbv : (x 3 - x 6) + t • (x 3 - x 2) = κ • cv := by
    rw [hκ, div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ h1q.ne', one_smul]
  have sc : ∀ y : ℝ³, ⟪y, (x 3 - x 6) + t • (x 3 - x 2)⟫ = κ * ⟪y, cv⟫ := fun y => by
    rw [hbv, real_inner_smul_right]
  have le_iff : ∀ i j : Fin 7, ⟪x i, (x 3 - x 6) + t • (x 3 - x 2)⟫ ≤ ⟪x j, (x 3 - x 6) + t • (x 3 - x 2)⟫ ↔
      ⟪x i, cv⟫ ≤ ⟪x j, cv⟫ := fun i j => by
    rw [sc, sc]; exact mul_le_mul_iff_of_pos_left hκp
  have n1 : ⟪F.N 1, (x 3 - x 6) + t • (x 3 - x 2)⟫ = 0 := by
    rw [sc, hcv, T24.Belt.inner_cap, F.zero 1 0 (by decide), F.zero 1 1 (by decide),
      F.zero 1 6 (by decide)]; ring
  have n0 : ⟪F.N 0, (x 3 - x 6) + t • (x 3 - x 2)⟫ < 0 := by
    rw [sc, hcv, T24.Belt.inner_cap, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
    have := F.neg 0 6 (by decide)
    have : omega3 x * F.f 0 (x 6) < 0 := mul_neg_of_pos_of_neg h3 this
    nlinarith
  have n2 : ⟪F.N 2, (x 3 - x 6) + t • (x 3 - x 2)⟫ < 0 := by
    rw [sc, hcv, T24.WallFoot.wall_f2]
    have := F.neg 2 1 (by decide)
    have : 0 < (omega3 x * omega5 x - 1) * -F.f 2 (x 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  have n4 : 0 < ⟪F.N 4, (x 3 - x 6) + t • (x 3 - x 2)⟫ := by
    rw [sc, hcv, T24.WallFoot.wall_f4]
    have := F.neg 4 1 (by decide)
    have : 0 < (1 + omega3 x) * -F.f 4 (x 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  by_contra hcon
  simp only [not_or] at hcon
  refine hL (E9Lex.lexAny_of_e9 F t ht _ rfl n1 n0 n2 n4 ?_ ?_)
  · simp only [le_iff]; exact hcon.1
  · simp only [le_iff]; exact hcon.2

/-- The four rows of 9'a (see `cell1_9pa`). -/
def Rows9pa (x : Fin 7 → ℝ³) : Prop :=
  let a := oblX0 x 4; let b := oblX2 x 4; let c := oblX6 x 4; let o3 := omega3 x
  0 ≤ -G00 x + o3 * G11 x + (o3 - 1) * h01 x ∧
  0 ≤ (a - 1) * G00 x + b * o3 * G11 x + ((1 - a) * o3 - b) * h01 x - c * h02 x - c * o3 * h12 x ∧
  0 ≤ o3 * G11 x - h01 x + h02 x + o3 * h12 x ∧
  0 ≤ a * G00 x + b * o3 * G11 x - (b + a * o3) * h01 x - (c - 1) * h02 x - (c - 1) * o3 * h12 x

/-- The four rows of 9a: `z6-z0`, `z5-z0`, `z6-z2`, `z5-z2` at `b = (1, 0, ω3)`. -/
def Rows9a (x : Fin 7 → ℝ³) : Prop :=
  let d := oblX0 x 5; let e := oblX2 x 5; let f := oblX6 x 5; let o3 := omega3 x
  0 ≤ -G00 x + o3 * G22 x + (o3 - 1) * h02 x ∧
  0 ≤ (d - 1) * G00 x + f * o3 * G22 x - e * h01 x - ((d - 1) * o3 + f) * h02 x - e * o3 * h12 x ∧
  0 ≤ o3 * G22 x + h01 x - h02 x + o3 * h12 x ∧
  0 ≤ d * G00 x + f * o3 * G22 x - (e - 1) * h01 x - (d * o3 + f) * h02 x - (e - 1) * o3 * h12 x

/-- The strict form of `F2a < 0 ∨ F2b < 0` (the 5b / 5'b rows of L3a). -/
def L3aDisj (x : Fin 7 → ℝ³) : Prop :=
  0 < ⟪x 3 - x 6, x 2 - x 0⟫ ∨ 0 < ⟪x 3 - x 2, x 6 - x 0⟫

/-- **Cell 1, rule E9: branch 9a is forced** (9b is impossible by `Cell1Leaves.not_9b`). -/
theorem cell1_9a (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hC : T24.CbarIn x)
    (hL : ¬ Gen.LexAny F) (hq : oblX2 x 3 < 1) : Rows9a x := by
  unfold Rows9a
  intro d e f o3
  have T := T24.M4.type24OfFac F
  have h3 : 0 < omega3 x := hC.1
  have h35 : 1 < omega3 x * omega5 x := T24.WallFoot.omega35_gt_one hC
  have r60 : ⟪x 6 - x 0, capView x 1 0 (omega3 x)⟫ = -G00 x + o3 * G22 x + (o3 - 1) * h02 x := by
    rw [depth_of_coords (u0 := -1) (u1 := 0) (u2 := 1) (by module)]; ring
  have r50 : ⟪x 5 - x 0, capView x 1 0 (omega3 x)⟫ =
      (d - 1) * G00 x + f * o3 * G22 x - e * h01 x - ((d - 1) * o3 + f) * h02 x - e * o3 * h12 x := by
    rw [depth_of_coords (u0 := d - 1) (u1 := e) (u2 := f) (by rw [T.rep 5]; module)]; ring
  have r62 : ⟪x 6 - x 2, capView x 1 0 (omega3 x)⟫ = o3 * G22 x + h01 x - h02 x + o3 * h12 x := by
    rw [depth_of_coords (u0 := 0) (u1 := -1) (u2 := 1) (by module)]; ring
  have r52 : ⟪x 5 - x 2, capView x 1 0 (omega3 x)⟫ =
      d * G00 x + f * o3 * G22 x - (e - 1) * h01 x - (d * o3 + f) * h02 x - (e - 1) * o3 * h12 x := by
    rw [depth_of_coords (u0 := d) (u1 := e - 1) (u2 := f) (by rw [T.rep 5]; module)]; ring
  rcases e9_fail F hL h3 h35 hq with ⟨h60, h62, h50, h52⟩ | ⟨h06, h05, h26, h25⟩
  · exfalso
    have hd : 0 < d := T.X0_pos (v := 5) (by decide)
    have hf0 : 0 < f := T.X6_pos (v := 5) (by decide)
    have hw5 : omega5 x * f = d + e - 1 := by
      show omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1
      unfold omega5; exact div_mul_cancel₀ _ hf0.ne'
    have hch : f < o3 * (d + e - 1) := by
      rw [← hw5]; nlinarith
    have h236 : f + e - 1 < d * o3 := by
      have ev := T24.M4.fac_eval F 7 5
      rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), T24.Belt.f7_rel F] at ev
      have := F.neg 7 5 (by decide)
      have := F.neg 7 1 (by decide)
      have e' : F.f 7 (x 5) = F.f 7 (x 1) * (1 + d * o3 - e - f) := by rw [ev]; ring
      nlinarith
    have hfo : f < d * o3 := by
      have := Cell1Leaves.ao3_gt_b d f e o3 h3 (by linarith) (by linarith)
      linarith
    have hh01 : 0 ≤ h01 x := by simp only [h01]; linarith [hO.1]
    have hh12 : 0 ≤ h12 x := by simp only [h12]; linarith [hO.2.2]
    refine Cell1Leaves.not_9b d e f o3 _ _ _ _ _ _ hd h3.le hfo (by linarith) hh01 hh12 (pd_Q F) ⟨?_, ?_⟩
    · have : 0 ≤ ⟪x 2 - x 5, capView x 1 0 (omega3 x)⟫ := by rw [inner_sub_left]; linarith
      rw [depth_of_coords (u0 := -d) (u1 := 1 - e) (u2 := -f) (by rw [T.rep 5]; module)] at this
      linarith
    · have : 0 ≤ ⟪x 2 - x 6, capView x 1 0 (omega3 x)⟫ := by rw [inner_sub_left]; linarith
      rw [depth_of_coords (u0 := 0) (u1 := 1) (u2 := -1) (by module)] at this; linarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← r60, inner_sub_left]; linarith
    · rw [← r50, inner_sub_left]; linarith
    · rw [← r62, inner_sub_left]; linarith
    · rw [← r52, inner_sub_left]; linarith

/-- **Cell 1, L3a:** `5b` / `5'b` rows cannot both hold, i.e. `F2a < 0 ∨ F2b < 0`. -/
theorem cell1_L3a (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hC : T24.CbarIn x)
    (hL : ¬ Gen.LexAny F) (hq : oblX2 x 3 < 1) (hr : oblX6 x 3 < 1) : L3aDisj x := by
  unfold L3aDisj
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have h1 : 0 < oblX0 x 3 * omega3 x := mul_pos hp hC.1
  have hh01 : 0 ≤ h01 x := by simp only [h01]; linarith [hO.1]
  have hh02 : 0 ≤ h02 x := by simp only [h02]; linarith [hO.2.1]
  have hh12 : 0 ≤ h12 x := by simp only [h12]; linarith [hO.2.2]
  have R1 := cell1_9pa F hO hC hL hr
  have R2 := cell1_9a F hO hC hL hq
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  have ra := row_F2a F
  have rb := row_F2b F
  rw [capView_x20] at ra
  rw [capView_x60] at rb
  have e1 : 0 ≤ ⟪x 6 - x 3, x 2 - x 0⟫ := by
    have := inner_sub_left (𝕜 := ℝ) (x 6) (x 3) (x 2 - x 0)
    have := inner_sub_left (𝕜 := ℝ) (x 3) (x 6) (x 2 - x 0)
    linarith [hcon.1]
  have e2 : 0 ≤ ⟪x 2 - x 3, x 6 - x 0⟫ := by
    have := inner_sub_left (𝕜 := ℝ) (x 2) (x 3) (x 6 - x 0)
    have := inner_sub_left (𝕜 := ℝ) (x 3) (x 2) (x 6 - x 0)
    linarith [hcon.2]
  refine Cell1Leaves.not_L3a (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (omega3 x) _ _ _ _ _ _ hp hw hq hr
    (by linarith) hh01 hh02 hh12 (pd_Q F) ⟨R1.1, ?_, R2.1, ?_⟩
  · rw [← ra]; exact e1
  · rw [← rb]; exact e2

/-- **`Hole24` on Cell 1** (`q = X2(3) < 1`, `r = X6(3) < 1`): the three branch facts. -/
theorem hole24_cell1 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : H24K.SAT.OB1 x)
    (hq : oblX2 x 3 < 1) (hr : oblX6 x 3 < 1) : Rows9pa x ∧ Rows9a x ∧ L3aDisj x :=
  have hC : T24.CbarIn x := h.1.1
  have hL : ¬ Gen.LexAny F := hole24_not_lexAny h
  ⟨cell1_9pa F hO hC hL hr, cell1_9a F hO hC hL hq, cell1_L3a F hO hC hL hq hr⟩

theorem coreRest_cell1 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : Corner.CoreRestDomain x F s t)
    (hq : oblX2 x 3 < 1) (hr : oblX6 x 3 < 1) : Rows9pa x ∧ Rows9a x ∧ L3aDisj x :=
  hole24_cell1 h.2.1 h.1 hq hr
