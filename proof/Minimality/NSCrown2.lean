module

public import Minimality.NSCrown

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.NSCrown Minimality.V025N7

namespace Minimality.NSCrown2

variable {x : Fin 7 → ℝ³}

/-! ## (1a) RN7 tangent equality in `A025/B025` form and `chi` -/

theorem rn7_B (F : S0xFac 9 s0x_S24 x) (hRN : G13Corner3Proof.RN7 x F) : B025 x = omega3 x * A025 x := by
  have h := K3Common.rn7_R1 F hRN
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  unfold A025 B025
  rw [g00, g01, g11]; linarith

/-- `chi = X + i + k - j = A025 - delta012 >= 0` on `RN7` (K3Common.rn7_chi). -/
theorem chi_nonneg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hRN : G13Corner3Proof.RN7 x F) :
    0 ≤ A025 x - delta012 x := by
  have hA := (v012_pos_of_ob1 F hO).1
  have h := K3Common.rn7_chi F hRN (by
    have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
    have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
    have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
    have := rn7_B F hRN
    unfold A025 B025 at this
    rw [g00, g01, g11] at this; linarith) (by
    have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
    have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
    rw [g01, g11] at hA; linarith)
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  unfold A025 delta012
  rw [g01, g02, g11, g12]; linarith

/-- the crown row at `x3` (copy of the `hT` inside `B17W.rC_le`), in Gram entries. -/
theorem hT_row (F : S0xFac 9 s0x_S24 x)
    (h23 : ⟪x 2, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫) :
    0 ≤ oblX0 x 3 * (Gm x 0 0 + omega3 x * Gm x 0 1) + (oblX2 x 3 - 1) * (Gm x 0 1 + omega3 x * Gm x 1 1) +
      oblX6 x 3 * (Gm x 0 2 + omega3 x * Gm x 1 2) := by
  have eb : C2E9.bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [C2E9.bE9, capView, one_smul, zero_smul, add_zero]
  have r3 := Minimality.Cell2LC.hrep x F 3
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  rw [g00, g01, g02, g11, g12]
  set e0 := x 0 - x 1 with he0
  set e2 := x 2 - x 1 with he2
  set e6 := x 6 - x 1 with he6
  have c02 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
  have c06 : ⟪e6, e0⟫ = ⟪e0, e6⟫ := real_inner_comm e0 e6
  have c26 : ⟪e6, e2⟫ = ⟪e2, e6⟫ := real_inner_comm e2 e6
  have h1 : ⟪x 3 - x 2, C2E9.bE9 x⟫ = ⟪x 3 - x 1, C2E9.bE9 x⟫ - ⟪e2, C2E9.bE9 x⟫ := by
    rw [← inner_sub_left]; congr 1; simp only [he2]; abel
  have h2 : 0 ≤ ⟪x 3 - x 2, C2E9.bE9 x⟫ := by rw [inner_sub_left]; linarith
  rw [h1, r3, eb] at h2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    c02, c06, c26] at h2
  linarith

/-- pure algebra: `w (j + w k) <= w X - i`. -/
private theorem crown_alg (X i j k g w p q r : ℝ) (hw : 0 < w) (hr : 1 < r) (hq : q ≤ 1)
    (hwp : w * p = q + r - 1) (hR : g + i = w * (X + i)) (hQ : 0 ≤ w * X - i)
    (hT : 0 ≤ p * (g + w * (-i)) + (q - 1) * (-i + w * X) + r * (-j + w * (-k))) :
    w * (j + w * k) ≤ w * X - i := by
  have a1 : r * (j + w * k) ≤ (p + q - 1) * (w * X - i) := by nlinarith only [hR, hw, hT, hr, hq, hwp]
  have h1 : w * (p + q - 1) ≤ r := by
    linarith only [mul_nonneg (sub_nonneg.2 hq) (by linarith : (0 : ℝ) ≤ 1 + w), hw, hwp, hq]
  have a2 : w * (r * (j + w * k)) ≤ w * ((p + q - 1) * (w * X - i)) :=
    mul_le_mul_of_nonneg_left a1 hw.le
  have a3 : w * (p + q - 1) * (w * X - i) ≤ r * (w * X - i) := mul_le_mul_of_nonneg_right h1 hQ
  by_contra hn
  push Not at hn
  have : r * (w * X - i) < r * (w * (j + w * k)) := mul_lt_mul_of_pos_left hn (by linarith)
  linarith only [a2, a3, this]

private theorem chi_zero_alg (X i j k w : ℝ) (hw : 0 < w) (hi : 0 ≤ i) (hk : 0 ≤ k)
    (hm : w * (j + w * k) ≤ w * X - i) (hchi : X + i + k - j ≤ 0) : i = 0 ∧ k = 0 ∧ j = X := by
  have e1 : 0 ≤ (1 + w) * i := mul_nonneg (by linarith) hi
  have e2 : 0 ≤ (w + w ^ 2) * k := mul_nonneg (by positivity) hk
  have e3 : w * (X + i + k - j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw.le hchi
  have hi0 : i = 0 := by nlinarith only [hi, hm, e2, e3, hw]
  have hk0 : k = 0 := by
    have : (w + w ^ 2) * k = 0 := by linarith only [e2, hm, e1, e3]
    rcases mul_eq_zero.1 this with h | h
    · exfalso; nlinarith [sq_nonneg w]
    · exact h
  subst hi0 hk0
  refine ⟨rfl, rfl, ?_⟩
  have : w * j ≤ w * X := by linarith
  have h2 : j ≤ X := le_of_mul_le_mul_left this hw
  linarith

/-- `chi > 0` on the crown (equality closes by the ordinary axis closer). -/
theorem chi_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) : 0 < A025 x - delta012 x := by
  have hO : OB1 x := hCR.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  obtain ⟨hq, -, -, hA, -⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨y30, y31, y32⟩ := yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hch := chi_nonneg F hO hRN
  by_contra hn
  push Not at hn
  have hch0 : A025 x - delta012 x = 0 := le_antisymm hn hch
  obtain ⟨hA', hB', hM', -⟩ := v012_pos_of_ob1 F hO
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw := Minimality.C2E9.omega3_pos_of_r F hr'
  have hwp := omega3_mul_X0 F
  have hRB := rn7_B F hRN
  have hT := hT_row F hA.2.1
  have hb : Gm x 0 1 ≤ 0 := hO.1
  have hj : Gm x 0 2 ≤ 0 := hO.2.1
  have hk : Gm x 1 2 ≤ 0 := hO.2.2
  unfold A025 delta012 at hch0
  unfold A025 B025 at hRB
  have hX : 0 < Gm x 1 1 := Axis24.gm_pos F 1
  -- Q > 0
  have hQ : 0 ≤ omega3 x * Gm x 1 1 - (-Gm x 0 1) := by
    by_contra hQn
    push Not at hQn
    have e : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 =
        (Gm x 1 1 - Gm x 0 1) * (omega3 x * Gm x 1 1 - (-Gm x 0 1)) := by
      have : Gm x 0 0 = omega3 x * (Gm x 1 1 - Gm x 0 1) + Gm x 0 1 := by linarith
      rw [this]; ring
    linarith only [mul_pos hA' (neg_pos.2 hQn), hM', e, hA', hQn]
  have key := crown_alg (Gm x 1 1) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) (Gm x 0 0) (omega3 x) (oblX0 x 3)
    (oblX2 x 3) (oblX6 x 3) hw hr' hq' hwp (by linarith) hQ (by
      have := hT; linarith only [hT])
  obtain ⟨hi0, hk0, hjX⟩ := chi_zero_alg (Gm x 1 1) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) (omega3 x) hw
    (by linarith) (by linarith) key (by linarith)
  have hac : 1 ≤ oblX0 x 4 + oblX6 x 4 := by
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have hl : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
      unfold omega4; field_simp
    linarith only [mul_pos hC.2.1 hb4, hl, hb4]
  exact hnl (AxisGen.axis_lexAny0' F hM hs ht hac (by linarith) (by linarith) (by linarith))

/-! ## (1b) `h7` from `b2 > 0` -/

theorem h7_of_b2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫) :
    0 < ⟪F.N 7, x 5 - x 0⟫ := by
  have hO : OB1 x := hCR.1
  have hchi := chi_pos hCR hRN hr
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hw := w_pos hCR
  have hRB := rn7_B F hRN
  have hH : 0 < H025 x := by
    rw [H025_eq, hRB]
    linarith only [mul_pos (by linarith : (0 : ℝ) < 1 + omega3 x) hchi, hw, hchi]
  have h0 := n0_W_neg F hAB
  rw [inner_neg_right] at h0
  have h2 := n2_V025_zero F
  rw [inner_neg_right] at h2
  exact n7_F5_pos F (v025_perp_20' x) (by linarith) (by linarith) (n7_W_pos F hH) hb2

/-! ## (2) `z6 < z2` from the `W` view (A32 eq. (10)), given `R <= P` -/

theorem z62_identity (F : S0xFac 9 s0x_S24 x) :
    (A025 x + B025 x) * ⟪x 6 - x 2, x 5 - x 0⟫ =
      ⟪x 6 - x 2, -V025 x⟫ - ⟪x 5 - x 0, x 2 - x 0⟫ * (A025 x - delta012 x) := by
  have hd : Yf x 5 0 = Yf x 5 2 * o5_of x - Yf x 5 1 + 1 := by
    have := yf52_mul_o5 F; linarith
  have hN : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    have := hxY F 5
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, this]; module
  have e62 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have e20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have h6 := inner_e6_V025 x
  have h2 := inner_e2_V025 x
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := rfl
  have y : ⟪x 6 - x 2, -V025 x⟫ = -(⟪x 6 - x 1, V025 x⟫ - ⟪x 2 - x 1, V025 x⟫) := by
    rw [inner_neg_right, e62, inner_sub_left]
  rw [y, h6, h2, hN, e62, e20]
  set e0 := x 0 - x 1 with he0
  set e2 := x 2 - x 1 with he2
  set e6 := x 6 - x 1 with he6
  have c02 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
  have c06 : ⟪e6, e0⟫ = ⟪e0, e6⟫ := real_inner_comm e0 e6
  have c26 : ⟪e6, e2⟫ = ⟪e2, e6⟫ := real_inner_comm e2 e6
  simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, c02, c06, c26]
  unfold A025 B025 delta012
  rw [g00, g01, g02, g11, g12, g22]
  rw [hd]
  field_simp
  ring

/-- `z6 < z2` at `N = x5 - x0` from `b2 > 0`, `chi > 0` and `z6 <= z2` at the `W` view (`R <= P`). -/
theorem z6_lt_z2_of_W (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫) (hchi : 0 < A025 x - delta012 x)
    (hRP : ⟪x 6, Wn x⟫ ≤ ⟪x 2, Wn x⟫) : ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ := by
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hc0 : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ := inv_pos.2 (mul_pos (yf52_pos' F) hAB)
  have hy : ⟪x 6 - x 2, -V025 x⟫ ≤ 0 := by
    have h : ⟪x 6 - x 2, Wn x⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    have e : ⟪x 6 - x 2, Wn x⟫ = (Yf x 5 2 * (A025 x + B025 x))⁻¹ * ⟪x 6 - x 2, -V025 x⟫ := by
      rw [Wn, real_inner_smul_right]
    rw [e] at h
    by_contra hn
    push Not at hn
    linarith only [mul_pos hc0 hn, h, hc0, hn]
  have id := z62_identity F
  have hlt : ⟪x 6 - x 2, x 5 - x 0⟫ < 0 := by
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg hAB.le hn, mul_pos hb2 hchi, hy, id, hAB, hn, hb2, hchi]
  rw [inner_sub_left] at hlt
  linarith

/-! ## (3) the reduction `NS38 ∨ NS46 ∨ named exceptions` from `b2 > 0` -/

/-- what is left after the crown reduction:
`NS38 ∨ NS46`, or `d > 1 ∧ s = 1` with `P11 ∨ P8 ∨ P9h`, or `d > 1 ∧ s < 1 ∧ b4 = b6`. -/
def CrownResidue (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  NS38 x ∨ NS46 x s ∨
    (1 < Yf x 5 0 ∧ s = 1 ∧ (P11 x ∨ P8 x ∨ P9h x)) ∨
    (1 < Yf x 5 0 ∧ s < 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫)

theorem crown_reduce_all {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2)
    (hb2d : 1 < Yf x 5 0 → 0 < ⟪x 5 - x 0, x 2 - x 0⟫) : CrownResidue x s := by
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  by_cases hd : Yf x 5 0 ≤ 1
  · have hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
      obtain ⟨hb1, hb12, -⟩ := cap_rows hCR hRN hr hd
      rw [real_inner_comm]; linarith
    have h7 := h7_of_b2 hCR hRN hr hb2
    obtain ⟨h1, h2⟩ := crown_reduce_le hCR hRN hr hd h7
    rcases lt_or_ge 1 s with hs1 | hs1
    · exact Or.inl (h1 hs1)
    · rcases h2 hs1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · push Not at hd
    have hb2 := hb2d hd
    have h7 := h7_of_b2 hCR hRN hr hb2
    have hb2' : 0 < ⟪x 2 - x 0, x 5 - x 0⟫ := by rw [real_inner_comm]; exact hb2
    rcases lt_trichotomy s 1 with hs1 | hs1 | hs1
    · by_cases hne : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫
      · exact Or.inr (Or.inr (Or.inr ⟨hd, hs1, hne⟩))
      · exact Or.inl (crown_reduce_gt_lt hCR hd h7 hb2' hs1 hne)
    · subst hs1
      have hM : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
      have h5 := (n5_F5_neg_iff F).2 hd
      rcases resS1_reduce F hM ht h5 h7 hb2' hnl with o | e
      · exact Or.inl (ns38_of_open38 o)
      · exact Or.inr (Or.inr (Or.inl ⟨hd, rfl, e⟩))
    · exact Or.inl (crown_reduce_gt hCR hRN hr hd h7 hb2' hs1)

/-! ## (4) leaf wrappers -/

/-- leaf `P10Rem2Small` from the reduced region. -/
theorem p10Rem2Small_of_reduced
    (hb2d : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
      BoxL1a x F → BoxR1a x F → 1 < Yf x 3 2 → Yf x 4 0 ≤ 1 → 1 < Yf x 5 0 →
      0 < ⟪x 5 - x 0, x 2 - x 0⟫)
    (hE : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
      1 < Yf x 3 2 → G13Corner3Proof.RN7 x F → Yf x 4 0 ≤ 1 → CrownResidue x s → False) :
    A8.P10Rem2Small := by
  intro x F s t hCR hL hR hr ha
  have hRN := A8.rn7_of_rem hCR hL hR hr ha
  exact hE x F s t hCR hr hRN ha
    (crown_reduce_all hCR hRN hr (hb2d x F s t hCR hL hR hr ha))

/-- leaf `RGt1Empty MixB`. -/
theorem rgt1_mixB_of_reduced
    (hb2d : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
      Wire60.MixB x F → 1 < Yf x 3 2 → 1 < Yf x 5 0 → 0 < ⟪x 5 - x 0, x 2 - x 0⟫)
    (hE : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
      Wire60.MixB x F → 1 < Yf x 3 2 → G13Corner3Proof.RN7 x F → CrownResidue x s → False) :
    Wire60.RGt1Empty Wire60.MixB := by
  intro x F s t hCR hb hr
  have hRN : G13Corner3Proof.RN7 x F := by
    rcases A8.flat5 hCR hb.1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hr (not_lt.2 h)
  exact hE x F s t hCR hb hr hRN (crown_reduce_all hCR hRN hr (hb2d x F s t hCR hb hr))

/-- leaf `RGt1Empty TTB` (the `TTB` box; the extra `Gm 0 2 = 0` conjunct is not used here). -/
theorem rgt1_ttb_of_reduced
    (hb2d : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
      Wire60.TTB x F → 1 < Yf x 3 2 → 1 < Yf x 5 0 → 0 < ⟪x 5 - x 0, x 2 - x 0⟫)
    (hE : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
      Wire60.TTB x F → 1 < Yf x 3 2 → G13Corner3Proof.RN7 x F → CrownResidue x s → False) :
    Wire60.RGt1Empty Wire60.TTB := by
  intro x F s t hCR hb hr
  have hRN : G13Corner3Proof.RN7 x F := by
    rcases A8.flat5 hCR hb.1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hr (not_lt.2 h)
  exact hE x F s t hCR hb hr hRN (crown_reduce_all hCR hRN hr (hb2d x F s t hCR hb hr))

end Minimality.NSCrown2
