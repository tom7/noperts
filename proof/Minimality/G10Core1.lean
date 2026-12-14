module

public import Minimality.G10DUWire
public import Minimality.W6Views

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G10Core1: formalization of Carbon A379 (hand) -- facet signs along `w6`, G1 has no (1,3) peaks,
the u8 -> w6(0) bridge, the grand-miracle `z5(0) > z0(0)`, and the G1 / F7A cell theorem.

Scratch file (module).
-/

namespace Minimality.G10Core1

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### 0. Positivity of frame coordinates -/

theorem yf3_0_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

theorem yf3_2_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 2 = oblX6 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)

theorem yf5_1_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  rw [show Yf x 5 1 = oblX2 x 5 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 5) (by decide)

theorem yf5_2_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)

/-! ### 1. Facet signs along `w6(u)` (A379 sec. 1) -/

theorem neg_mul_lt_iff' {a y : ℝ} (ha : a < 0) : a * y < 0 ↔ 0 < y := by
  constructor <;> intro h <;> nlinarith

theorem pos_mul_pos_iff' {a y : ℝ} (ha : a < 0) : 0 < a * y ↔ y < 0 := by
  constructor <;> intro h <;> nlinarith

/-- `N0 . w6(u) < 0 <-> u f < r` (multiplied out). -/
theorem n0_w6_neg_iff (F : S0xFac 9 s0x_S24 x) (u : ℝ) :
    ⟪F.N 0, w6 x u⟫ < 0 ↔ u * Yf x 5 2 < Yf x 3 2 := by
  rw [w6_f0_frame, neg_mul_lt_iff' (F.neg 0 6 (by decide))]
  constructor <;> intro h <;> linarith

/-- `N1 . w6(u) < 0 <-> u (e - 1) < q - 1` (at `u = 0`: `q > 1`). -/
theorem n1_w6_neg_iff (F : S0xFac 9 s0x_S24 x) (u : ℝ) :
    ⟪F.N 1, w6 x u⟫ < 0 ↔ u * (Yf x 5 1 - 1) < Yf x 3 1 - 1 := by
  rw [w6_f1_frame, neg_mul_lt_iff' (F.neg 1 2 (by decide))]
  constructor <;> intro h <;> linarith

/-- `N5 . w6(u) > 0 <-> p < u d`. -/
theorem n5_w6_pos_iff (F : S0xFac 9 s0x_S24 x) (u : ℝ) :
    0 < ⟪F.N 5, w6 x u⟫ ↔ Yf x 3 0 < u * Yf x 5 0 := by
  rw [w6_f5_frame, pos_mul_pos_iff' (F.neg 5 0 (by decide))]
  constructor <;> intro h <;> linarith

/-- `N4 . w6(0) = (-f_4(x1)) (p + r - o4 (q - 1))`. -/
theorem n4_w6_zero_eq (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    ⟪F.N 4, w6 x 0⟫ = (-F.f 4 (x 1)) * (Yf x 3 0 + Yf x 3 2 - omega4 x * (Yf x 3 1 - 1)) := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have hp := (yf3_0_pos' F).ne'
  have ho3 := omega3_mul_p' F
  rw [w6_f4_t F hC 0]
  have hT : (1 + omega4 x) * Yf x 3 0 * (t4 x - t6 x) =
      (1 + omega3 x) * Yf x 3 0 - (1 + omega4 x) * (Yf x 3 1 - 1) := by
    unfold t4 t6; field_simp
  rw [hT, zero_mul, add_zero]
  congr 1
  linear_combination ho3

/-- `N4 . w6(0) > 0 <-> o4 (q - 1) < p + r` (`<-> t6 < t4`). -/
theorem n4_w6_zero_pos_iff (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < ⟪F.N 4, w6 x 0⟫ ↔ omega4 x * (Yf x 3 1 - 1) < Yf x 3 0 + Yf x 3 2 := by
  have hk : 0 < -F.f 4 (x 1) := neg_pos.2 (F.neg 4 1 (by decide))
  rw [n4_w6_zero_eq F hC]
  constructor
  · intro h; have := (mul_pos_iff_of_pos_left hk).1 h; linarith
  · intro h; exact mul_pos hk (by linarith)

/-! ### 2. THEOREM-G1-NO-13-PEAKS -/

theorem frame_quad_pos' (F : S0xFac 9 s0x_S24 x) (a1 a2 : ℝ) (h1 : 0 < a1) :
    0 < a1 ^ 2 * ⟪x 2 - x 1, x 2 - x 1⟫ + 2 * a1 * a2 * ⟪x 2 - x 1, x 6 - x 1⟫ +
      a2 ^ 2 * ⟪x 6 - x 1, x 6 - x 1⟫ := by
  have hE := frameE_det_ne_of_fac F
  have hw : (![0, a1, a2] : Fin 3 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 1; simp at this; linarith
  have h := Minimality.CoverOB1.frameGram_quad x 1 0 2 6 hE _ hw
  simp [Fin.sum_univ_three, Minimality.CoverOB1.frameGram] at h
  have c := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  rw [c] at h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [h]

/-- **THEOREM-G1-NO-13-PEAKS (heights).** With `N0 < 0` (alpha2 > 0), `N1 < 0` (alpha1 > 0),
`N5 > 0` (alpha0 < 0) at `w6(u)`, and OB1:
`alpha1 (z2 - z1) + alpha2 (z6 - z1) > 0`. -/
theorem g1_no13 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {u : ℝ}
    (hN0 : ⟪F.N 0, w6 x u⟫ < 0) (hN1 : ⟪F.N 1, w6 x u⟫ < 0) (hN5 : 0 < ⟪F.N 5, w6 x u⟫) :
    0 < ((Yf x 3 1 - 1) - u * (Yf x 5 1 - 1)) * (zt6 x u 2 - zt6 x u 1) +
      (Yf x 3 2 - u * Yf x 5 2) * (zt6 x u 6 - zt6 x u 1) := by
  have ha2 : 0 < Yf x 3 2 - u * Yf x 5 2 := by
    have := (n0_w6_neg_iff F u).1 hN0; linarith
  have ha1 : 0 < (Yf x 3 1 - 1) - u * (Yf x 5 1 - 1) := by
    have := (n1_w6_neg_iff F u).1 hN1; linarith
  have ha0 : Yf x 3 0 - u * Yf x 5 0 < 0 := by
    have := (n5_w6_pos_iff F u).1 hN5; linarith
  obtain ⟨h01, h02, h12⟩ := hO
  have hq := frame_quad_pos' F _ (Yf x 3 2 - u * Yf x 5 2) ha1
  have c01 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c02 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have c12 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  have hz1 : zt6 x u 1 = 0 := by simp [zt6]
  have e2 : zt6 x u 2 = (Yf x 3 0 - u * Yf x 5 0) * ⟪x 2 - x 1, x 0 - x 1⟫ +
      ((Yf x 3 1 - 1) - u * (Yf x 5 1 - 1)) * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (Yf x 3 2 - u * Yf x 5 2) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    unfold zt6; rw [w6_frame F u]
    simp only [inner_add_right, real_inner_smul_right]
  have e6 : zt6 x u 6 = (Yf x 3 0 - u * Yf x 5 0) * ⟪x 6 - x 1, x 0 - x 1⟫ +
      ((Yf x 3 1 - 1) - u * (Yf x 5 1 - 1)) * ⟪x 6 - x 1, x 2 - x 1⟫ +
      (Yf x 3 2 - u * Yf x 5 2) * ⟪x 6 - x 1, x 6 - x 1⟫ := by
    unfold zt6; rw [w6_frame F u]
    simp only [inner_add_right, real_inner_smul_right]
  rw [hz1, e2, e6]
  rw [show ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ from c01,
    show ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ from c02,
    show ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ from c12]
  generalize Yf x 3 0 - u * Yf x 5 0 = a0 at *
  generalize (Yf x 3 1 - 1) - u * (Yf x 5 1 - 1) = a1 at *
  generalize Yf x 3 2 - u * Yf x 5 2 = a2 at *
  nlinarith [mul_nonneg (neg_nonneg.2 ha0.le) (mul_nonneg ha1.le (neg_nonneg.2 h01)),
    mul_nonneg (neg_nonneg.2 ha0.le) (mul_nonneg ha2.le (neg_nonneg.2 h02))]

/-- Alternation pattern with peaks `z6`, `z2` on the rim `1-6-3-2` (the only G1 failure). -/
def Alt62 (x : Fin 7 → ℝ³) (u : ℝ) : Prop :=
  zv x u 1 < zv x u 6 ∧ zv x u 3 < zv x u 6 ∧ zv x u 1 < zv x u 2 ∧ zv x u 3 < zv x u 2

theorem zv_lt_of_zt6 {u : ℝ} {i j : Fin 7} (h : zt6 x u i < zt6 x u j) : zv x u i < zv x u j := by
  apply zl_lt_of_lt0
  unfold zt6 at h
  rw [inner_sub_left, inner_sub_left] at h
  linarith

/-- Vertex 1 is never a (weak) peak of the rim `1-6-3-2` at `w6(u)`. -/
theorem g1_not_peak1 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {u : ℝ}
    (hN0 : ⟪F.N 0, w6 x u⟫ < 0) (hN1 : ⟪F.N 1, w6 x u⟫ < 0) (hN5 : 0 < ⟪F.N 5, w6 x u⟫) :
    zv x u 1 < zv x u 2 ∨ zv x u 1 < zv x u 6 := by
  have h := g1_no13 F hO hN0 hN1 hN5
  have ha2 : 0 < Yf x 3 2 - u * Yf x 5 2 := by
    have := (n0_w6_neg_iff F u).1 hN0; linarith
  have ha1 : 0 < (Yf x 3 1 - 1) - u * (Yf x 5 1 - 1) := by
    have := (n1_w6_neg_iff F u).1 hN1; linarith
  by_contra hc
  push Not at hc
  have h2 : zt6 x u 2 ≤ zt6 x u 1 := by
    by_contra h'; exact absurd (zv_lt_of_zt6 (not_le.1 h')) (not_lt.2 hc.1)
  have h6 : zt6 x u 6 ≤ zt6 x u 1 := by
    by_contra h'; exact absurd (zv_lt_of_zt6 (not_le.1 h')) (not_lt.2 hc.2)
  nlinarith [mul_nonneg ha1.le (sub_nonneg.2 h2), mul_nonneg ha2.le (sub_nonneg.2 h6)]

/-- **G1 closes unless the (2, 6) pattern** (`isRupert_F8_rimG1` with unimodality discharged). -/
theorem isRupert_G1_of_not_alt62 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (u : ℝ) (hu : 1 < u)
    (hN8 : ⟪F.N 8, w6 x u⟫ = 0) (hN0 : ⟪F.N 0, w6 x u⟫ < 0) (hN1 : ⟪F.N 1, w6 x u⟫ < 0)
    (hN5 : 0 < ⟪F.N 5, w6 x u⟫)
    (hinj : Function.Injective
      (fun i : ZMod 4 => zv x u ((![1, 6, 3, 2] : ZMod 4 → Fin 7) i)))
    (hA : ¬ Alt62 x u) : IsRupert (univ.image x) := by
  refine isRupert_F8_rimG1_ntm F u hu hN8 hN0 hN1 hN5 hinj ?_
  apply noTwoMaxC4
  rintro (⟨h1, h2, h3, h4⟩ | h)
  · have h1' : zv x u 2 < zv x u 1 := h1
    have h2' : zv x u 6 < zv x u 1 := h2
    rcases g1_not_peak1 F hO hN0 hN1 hN5 with h' | h'
    · exact absurd h' (not_lt.2 h1'.le)
    · exact absurd h' (not_lt.2 h2'.le)
  · exact hA h

/-- **Consequence.** If the rim `1-6-3-2` is not unimodal at `u8`, then `z2, z6` are the two peaks. -/
theorem g1_fail_alt62 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (u : ℝ) (hu : 1 < u)
    (hN8 : ⟪F.N 8, w6 x u⟫ = 0) (hN0 : ⟪F.N 0, w6 x u⟫ < 0) (hN1 : ⟪F.N 1, w6 x u⟫ < 0)
    (hN5 : 0 < ⟪F.N 5, w6 x u⟫)
    (hinj : Function.Injective
      (fun i : ZMod 4 => zv x u ((![1, 6, 3, 2] : ZMod 4 → Fin 7) i)))
    (hnot : ¬ IsRupert (univ.image x)) : Alt62 x u := by
  by_contra hA
  exact hnot (isRupert_G1_of_not_alt62 F hO u hu hN8 hN0 hN1 hN5 hinj hA)

/-! ### 3. The bridge `u8 -> w6(0)` -/

/-- **[ID-U8-Z32]** -/
theorem id_u8_z32 (x : Fin 7 → ℝ³) (u : ℝ) :
    zt6 x u 2 - zt6 x u 3 = u * (zt6 x 0 5 - zt6 x 0 2) - ⟪x 3 - x 2, x 3 - x 2⟫ := by
  have e1 : zt6 x u 2 - zt6 x u 3 = ⟪x 2 - x 3, w6 x u⟫ := by
    unfold zt6; rw [← inner_sub_left]; congr 1; abel
  have e2 : zt6 x 0 5 - zt6 x 0 2 = ⟪x 5 - x 2, w6 x 0⟫ := by
    unfold zt6; rw [← inner_sub_left]; congr 1; abel
  have e3 : x 2 - x 3 = -(x 3 - x 2) := by abel
  have c := real_inner_comm (x 3 - x 2) (x 5 - x 2)
  have hw0 : w6 x 0 = x 3 - x 2 := by simp [w6]
  have hwu : w6 x u = (x 3 - x 2) - u • (x 5 - x 2) := rfl
  rw [e1, e2, e3, hw0, hwu]
  generalize x 3 - x 2 = a at *
  generalize x 5 - x 2 = b at *
  simp only [inner_neg_left, inner_sub_right, inner_sub_left, real_inner_smul_right]
  linear_combination (-u) * c

/-- **[ID-U8-Z35]** -/
theorem id_u8_z35 (x : Fin 7 → ℝ³) (u : ℝ) :
    u * (zt6 x 0 3 - zt6 x 0 5) = (u - 1) * ⟪x 3 - x 2, x 3 - x 2⟫ + (zt6 x u 3 - zt6 x u 2) := by
  have e1 : zt6 x u 3 - zt6 x u 2 = ⟪x 3 - x 2, w6 x u⟫ := by
    unfold zt6; rw [← inner_sub_left]; congr 1; abel
  have e2 : zt6 x 0 3 - zt6 x 0 5 = ⟪x 3 - x 5, w6 x 0⟫ := by
    unfold zt6; rw [← inner_sub_left]; congr 1; abel
  have e3 : x 3 - x 5 = (x 3 - x 2) - (x 5 - x 2) := by abel
  have c := real_inner_comm (x 3 - x 2) (x 5 - x 2)
  have hw0 : w6 x 0 = x 3 - x 2 := by simp [w6]
  have hwu : w6 x u = (x 3 - x 2) - u • (x 5 - x 2) := rfl
  rw [e1, e2, e3, hw0, hwu]
  generalize x 3 - x 2 = a at *
  generalize x 5 - x 2 = b at *
  simp only [inner_neg_left, inner_sub_right, inner_sub_left, real_inner_smul_right]
  linear_combination (-u) * c

/-- `z2(u8) > z3(u8)` (with `u8 > 0`) forces `z5(0) > z2(0)`. -/
theorem z5_gt_z2_of_u8 (x : Fin 7 → ℝ³) {u : ℝ} (hu : 0 < u) (h : zt6 x u 3 < zt6 x u 2) :
    zt6 x 0 2 < zt6 x 0 5 := by
  have hid := id_u8_z32 x u
  have hn : 0 ≤ ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_nonneg
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hu.le (sub_nonneg.2 hc)]

/-! ### 4. GRAND-MIRACLE-W60 -/

/-- Pure real core of the grand miracle. -/
theorem gm_real {A B A' B' p q r o3 T0 T1 T2 P P' : ℝ} (hB : 0 < B) (hB' : 0 < B') (ho : 0 < o3)
    (hbox : B ≤ o3 * A) (hbox' : B' ≤ o3 * A') (hop : o3 * p = q + r - 1) (hq : 1 < q)
    (hr : 0 < r) (hT0 : T0 ≤ 0) (hP : A * T0 + B * T1 = P) (hP' : A' * T0 + B' * T2 = P')
    (hPp : 0 < P) (hPp' : 0 < P') : 0 < p * T0 + (q - 1) * T1 + r * T2 := by
  have hK : o3 * (B * B' * p - (q - 1) * B' * A - r * B * A') ≤ 0 := by
    have e : o3 * (B * B' * p - (q - 1) * B' * A - r * B * A') =
        -((q - 1) * B' * (o3 * A - B)) - r * B * (o3 * A' - B') + B * B' * (o3 * p - (q + r - 1)) := by
      ring
    rw [e, hop, sub_self, mul_zero, add_zero]
    have h1 : 0 ≤ (q - 1) * B' * (o3 * A - B) :=
      mul_nonneg (mul_nonneg (by linarith) hB'.le) (by linarith)
    have h2 : 0 ≤ r * B * (o3 * A' - B') := mul_nonneg (mul_nonneg hr.le hB.le) (by linarith)
    linarith
  have hK0 : B * B' * p - (q - 1) * B' * A - r * B * A' ≤ 0 := by
    by_contra h; push Not at h; nlinarith [mul_pos ho h]
  have hG : B * B' * (p * T0 + (q - 1) * T1 + r * T2) =
      (q - 1) * B' * P + r * B * P' + T0 * (B * B' * p - (q - 1) * B' * A - r * B * A') := by
    linear_combination ((q - 1) * B') * hP + (r * B) * hP'
  have hpos : 0 < B * B' * (p * T0 + (q - 1) * T1 + r * T2) := by
    rw [hG]
    have a1 : 0 < (q - 1) * B' * P := mul_pos (mul_pos (by linarith) hB') hPp
    have a2 : 0 < r * B * P' := mul_pos (mul_pos hr hB) hPp'
    have a3 : 0 ≤ T0 * (B * B' * p - (q - 1) * B' * A - r * B * A') :=
      mul_nonneg_of_nonpos_of_nonpos hT0 hK0
    linarith
  by_contra h; push Not at h
  nlinarith [mul_pos hB hB']

/-- `BoxL1`'s `N7` half in shape form: `N7 . V012 <= 0` gives `B <= o3 A`. -/
theorem box_n7 (F : S0xFac 9 s0x_S24 x) (h : ⟪F.N 7, V012 x⟫ ≤ 0) :
    Gm x 0 0 - Gm x 0 1 ≤ omega3 x * (Gm x 1 1 - Gm x 0 1) := by
  have hp := yf3_0_pos' F
  have ho3 := omega3_mul_p' F
  have ev73 := w6_fexp F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev73
  have h70 : Yf x 3 0 * ⟪F.N 7, x 0 - x 1⟫ =
      -(Yf x 3 1 + Yf x 3 2 - 1) * (-F.f 7 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev73
  have h72 : ⟪F.N 7, x 2 - x 1⟫ = -F.f 7 (x 1) := by
    rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub]
  have hdot : ⟪F.N 7, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * ⟪F.N 7, x 0 - x 1⟫ +
      (Gm x 0 0 - Gm x 0 1) * ⟪F.N 7, x 2 - x 1⟫ := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have key : Yf x 3 0 * ⟪F.N 7, V012 x⟫ = (-F.f 7 (x 1)) *
      (Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) - (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1)) := by
    rw [hdot, h72]; linear_combination (Gm x 1 1 - Gm x 0 1) * h70
  have hk : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have h1 : Yf x 3 0 * ⟪F.N 7, V012 x⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le h
  rw [key] at h1
  have h2 : Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) - (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1) ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hk hc]
  rw [← ho3] at h2
  by_contra hc; push Not at hc
  nlinarith [mul_pos hp (sub_pos.2 hc)]

/-- `P = <x_i - x0, V012> > 0` from `h012 x i > 1`. -/
theorem inner_V012_pos {x : Fin 7 → ℝ³} (hM : 0 < M22_012 x) (hh0 : h012 x 0 = 1) {i : Fin 7}
    (hi : 1 < h012 x i) : 0 < ⟪x i - x 0, V012 x⟫ := by
  have e : ⟪x i - x 0, V012 x⟫ = ⟪x i - x 1, V012 x⟫ - ⟪x 0 - x 1, V012 x⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have h1 : ⟪x i - x 1, V012 x⟫ = M22_012 x * h012 x i := by
    rw [h012_eq_def]; field_simp
  have h2 : ⟪x 0 - x 1, V012 x⟫ = M22_012 x * h012 x 0 := by
    rw [h012_eq_def]; field_simp
  rw [e, h1, h2, hh0]
  nlinarith

/-- **[GRAND-MIRACLE-W60]**: on `BoxL1 /\ BoxR1` with `q > 1`, `d <= 1`, `h012 x 5 > 1`
(`V012` at `x5`) and `h012 (x o pi24) 4 > 1` (`V016` at `x5`): `z5(0) > z0(0)`. -/
theorem grand_miracle_w60 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hL1 : BoxL1 x F) (hR1 : BoxR1 x F)
    (hq : 1 < Yf x 3 1) (hd : Yf x 5 0 ≤ 1) (h5 : 1 < h012 x 5)
    (h5' : 1 < h012 (x ∘ pi24) 4) : zt6 x 0 0 < zt6 x 0 5 := by
  have hCR' := G13Assembly2.coreRest_mirror hCR hR
  have hO := hCR.1
  have hO' := hCR'.1
  have B0 := Minimality.G13TieCProof.base_of_ob1 F hO
  have B1 := Minimality.G13TieCProof.base_of_ob1 (sym24 F) hO'
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  obtain ⟨hA', hB', -, -⟩ := v012_pos_of_ob1 (sym24 F) hO'
  have hbox := box_n7 F hL1.2
  have hbox'' := box_n7 (sym24 F) (show ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ ≤ 0 from hR1.2)
  have ho3' : omega3 (x ∘ pi24) = omega3 x := omega3_comp_pi24 x
  rw [ho3'] at hbox''
  have e11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
  have e01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
  have e00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
  have hA'' : 0 < Gm x 2 2 - Gm x 0 2 := hA'
  have hB'' : 0 < Gm x 0 0 - Gm x 0 2 := hB'
  rw [e11, e01, e00] at hbox''
  have ho : 0 < omega3 x := by
    have := omega3_mul_p' F
    have hp := yf3_0_pos' F
    have hq1 : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [yf3_2_pos' F]
    by_contra hc; push Not at hc; nlinarith [mul_nonneg (neg_nonneg.2 hc) hp.le]
  -- positivity of P, P'
  have hP : 0 < ⟪x 5 - x 0, V012 x⟫ := inner_V012_pos B0.hMpos B0.hh0 h5
  have hP' : 0 < ⟪x 5 - x 0, V012 (x ∘ pi24)⟫ :=
    inner_V012_pos (x := x ∘ pi24) B1.hMpos B1.hh0 (i := 4) h5'
  have hV : V012 x = (Gm x 1 1 - Gm x 0 1) • (x 0 - x 1) + (Gm x 0 0 - Gm x 0 1) • (x 2 - x 1) :=
    V012_eq x
  have hV' : V012 (x ∘ pi24) =
      (Gm x 2 2 - Gm x 0 2) • (x 0 - x 1) + (Gm x 0 0 - Gm x 0 2) • (x 6 - x 1) := by
    rw [V012_eq]; rfl
  have hw : w6 x 0 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) +
      Yf x 3 2 • (x 6 - x 1) := by
    have := w6_frame F 0; simpa using this
  have hz : zt6 x 0 5 - zt6 x 0 0 = ⟪x 5 - x 0, w6 x 0⟫ := by
    unfold zt6; rw [← inner_sub_left]; congr 1; abel
  have hS : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) +
      Yf x 5 2 • (x 6 - x 1) := by
    have h5v := frame_vec F 5
    have : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    rw [this, h5v]; module
  have hT0 : ⟪x 5 - x 0, x 0 - x 1⟫ ≤ 0 := by
    rw [hS]
    simp only [inner_add_left, real_inner_smul_left]
    have h01 := hO.1
    have h02 := hO.2.1
    have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
    have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
    have e1 := yf5_1_pos' F
    have e2 := yf5_2_pos' F
    have g0 : 0 ≤ ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_nonneg
    rw [c1, c2]
    nlinarith [mul_nonneg e1.le (neg_nonneg.2 h01), mul_nonneg e2.le (neg_nonneg.2 h02),
      mul_nonneg (sub_nonneg.2 hd) g0]
  have hcore := gm_real (A := Gm x 1 1 - Gm x 0 1) (B := Gm x 0 0 - Gm x 0 1)
    (A' := Gm x 2 2 - Gm x 0 2) (B' := Gm x 0 0 - Gm x 0 2) (p := Yf x 3 0) (q := Yf x 3 1)
    (r := Yf x 3 2) (o3 := omega3 x) (T0 := ⟪x 5 - x 0, x 0 - x 1⟫)
    (T1 := ⟪x 5 - x 0, x 2 - x 1⟫) (T2 := ⟪x 5 - x 0, x 6 - x 1⟫)
    (P := ⟪x 5 - x 0, V012 x⟫) (P' := ⟪x 5 - x 0, V012 (x ∘ pi24)⟫)
    hB hB'' ho hbox hbox'' (omega3_mul_p' F) hq (yf3_2_pos' F) hT0
    (by rw [hV, inner_add_right, real_inner_smul_right, real_inner_smul_right])
    (by rw [hV', inner_add_right, real_inner_smul_right, real_inner_smul_right]) hP hP'
  have : zt6 x 0 5 - zt6 x 0 0 = Yf x 3 0 * ⟪x 5 - x 0, x 0 - x 1⟫ +
      (Yf x 3 1 - 1) * ⟪x 5 - x 0, x 2 - x 1⟫ + Yf x 3 2 * ⟪x 5 - x 0, x 6 - x 1⟫ := by
    rw [hz, hw]; simp only [inner_add_right, real_inner_smul_right]
  linarith

/-- `h012 x 5 > 1` from `S5_num > 0`. -/
theorem h5_of_S5 (F : S0xFac 9 s0x_S24 x) (hM : 0 < M22_012 x) (hS5 : 0 < Minimality.ChainTails3.S5_num x) :
    1 < h012 x 5 := by
  have h := Minimality.ChainTails12.h012_5_sub_2_eq F hM.ne'
  have h2 := (h012_026 F hM.ne').2.1
  rw [h2] at h
  by_contra hc; push Not at hc
  nlinarith

/-- `h012 (x o pi24) 4 > 1` on `BoxR1a` from the isolated corners (`G10DUCornerL`). -/
theorem h5'_of_cornerL (hC : G10DUCornerL) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hR : ¬ IsRupert (univ.image x)) (hb : BoxR1a x F) :
    1 < h012 (x ∘ pi24) 4 := by
  obtain ⟨hK, hne⟩ := k7_of_cornerL_mirror hC hCR hb
  have hCR' := G13Assembly2.coreRest_mirror hCR hR
  have hR' : ¬ IsRupert (univ.image (x ∘ pi24)) := fun h => hR (isRupert_of_comp_pi24 h)
  have h4 := Minimality.BoxV012Proof.h4_ge_one (sym24 F) hCR' hR'
    (show ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ ≤ 0 from hb.1.1) hK
  exact lt_of_le_of_ne h4 (Ne.symm hne)

/-! ### 5. The cell theorem (G1 or F7A) -/

/-- **ISOLATED (named Prop):** the sign facts at `u8`: `u8 > 1`, `N8 . w6(u8) = 0`, `N0, N1 < 0`, `N5 > 0`. -/
def U8Signs (F : S0xFac 9 s0x_S24 x) (u : ℝ) : Prop :=
  1 < u ∧ ⟪F.N 8, w6 x u⟫ = 0 ∧ ⟪F.N 0, w6 x u⟫ < 0 ∧ ⟪F.N 1, w6 x u⟫ < 0 ∧
    0 < ⟪F.N 5, w6 x u⟫

/-- **ISOLATED (named Prop):** F7A pattern II: peaks `5, 6` on the rim `0-5-3-6` at `w6(0)`. -/
def F7APatII (x : Fin 7 → ℝ³) : Prop := zv x 0 3 < zv x 0 5 ∧ zv x 0 3 < zv x 0 6

/-- **ISOLATED (named Prop):** when G1 fails (the (2,6) pattern), `N4 . w6(0) > 0` (hypothesis
`hN4` of `isRupert_F7_rimA`). -/
def G1FailN4 (F : S0xFac 9 s0x_S24 x) (u : ℝ) : Prop := Alt62 x u → 0 < ⟪F.N 4, w6 x 0⟫

/-- F7A closes unless pattern II, given `z5(0) > z0(0)`. -/
theorem isRupert_F7A_of_not_patII (F : S0xFac 9 s0x_S24 x) (hN1 : ⟪F.N 1, w6 x 0⟫ < 0)
    (hN4 : 0 < ⟪F.N 4, w6 x 0⟫) (h05 : zt6 x 0 0 < zt6 x 0 5)
    (hinj : Function.Injective
      (fun i : ZMod 4 => zv x 0 ((![0, 5, 3, 6] : ZMod 4 → Fin 7) i)))
    (hII : ¬ F7APatII x) : IsRupert (univ.image x) := by
  refine isRupert_F7_rimA_ntm F hN1 hN4 hinj ?_
  apply noTwoMaxC4
  rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · have h2' : zv x 0 5 < zv x 0 0 := h2
    exact absurd (zv_lt_of_zt6 h05) (not_lt.2 h2'.le)
  · have h2' : zv x 0 3 < zv x 0 5 := h2
    have h4' : zv x 0 3 < zv x 0 6 := h4
    exact hII ⟨h2', h4'⟩

/-- **CELL THEOREM.** First disjunct of `G10DUCore` (`S5_num > 0`), with `u8` data `U8Signs`,
`q > 1`, `d <= 1`: Rupert unless the isolated Props fail. -/
theorem cell_G1_F7A (hC : G10DUCornerL) (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hL : BoxL1a x F) (hR : BoxR1a x F) (hS5 : 0 < Minimality.ChainTails3.S5_num x)
    {u : ℝ} (hU : U8Signs F u) (hq : 1 < Yf x 3 1) (hd : Yf x 5 0 ≤ 1)
    (hinj8 : Function.Injective
      (fun i : ZMod 4 => zv x u ((![1, 6, 3, 2] : ZMod 4 → Fin 7) i)))
    (hinj0 : Function.Injective
      (fun i : ZMod 4 => zv x 0 ((![0, 5, 3, 6] : ZMod 4 → Fin 7) i)))
    (hII : ¬ F7APatII x) (hN4 : G1FailN4 F u) : IsRupert (univ.image x) := by
  by_contra hnot
  obtain ⟨hu, hN8, hN0, hN1, hN5⟩ := hU
  have hO := hCR.1
  by_cases hA : Alt62 x u
  · have h5 := h5_of_S5 F (Minimality.G13TieCProof.base_of_ob1 F hO).hMpos hS5
    have h5' := h5'_of_cornerL hC hCR hnot hR
    have hgm := grand_miracle_w60 F hCR hnot hL.1 (show BoxL1 (x ∘ pi24) (sym24 F) from hR.1)
      hq hd h5 h5'
    have hN1' : ⟪F.N 1, w6 x 0⟫ < 0 := by
      rw [n1_w6_neg_iff]; simpa using hq
    exact hnot (isRupert_F7A_of_not_patII F hN1' (hN4 hA) hgm hinj0 hII)
  · exact hnot (isRupert_G1_of_not_alt62 F hO u hu hN8 hN0 hN1 hN5 hinj8 hA)

end Minimality.G10Core1
