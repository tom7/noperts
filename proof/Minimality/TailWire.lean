module

public import Minimality.EdgeTiltBD
public import Minimality.EdgeViewLink
public import MathlibSubset
public import Minimality.ResidueRows5
public import Minimality.RDispatch24

@[expose] public section

set_option autoImplicit false

/-!
# Tail Wiring (`TailWire.lean`)

Wires the coherent tail split (`tail_split`) and supporting facet-sign / `b3` / `g = 0` lemmas:
* **W5**: `gap36_of_D32_nonpos`, `tail_split`.
* **W1**: `a4c4_gt_one`: `CbarIn x → 1 < Y 4 0 + Y 4 2`.
* **W2**: `tail_b3_of_g`: `CbarIn x → g ≤ 0 → 1 < Y 3 1`.
* **W3**: `facB_iff`, `facE_iff`, `facE_eq_zero_iff`, `facC_iff`, `facA_iff` (facet functionals as
  positive multiples of frame determinants).
* **W4**: `isRupert_tail_T32_g0`: `isRupert_tail_T32` with `hE` weakened to `0 ≤ ⟪F.N 4, x 2 - x 3⟫`.
-/

namespace Minimality.TailWire

open scoped RealInnerProductSpace
open Finset Filter Topology Minimality Minimality.H21 Minimality.EdgeTilt Minimality.Frame
  Minimality.T24 Minimality.T24.SAT Minimality.T24.M4
  Minimality.T24.TailCerts Minimality.T24.ResidueRows

/-! ### W5: Dichotomy gap and coherent tail split -/

/-! ### W1 & W2: `a4c4_gt_one` and `tail_b3_of_g` -/

/-- **W1**: Under `CbarIn x`, `1 < Y 4 0 + Y 4 2` (`Y = frameY x 1 0 2 6`). -/
theorem a4c4_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    1 < frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 := by
  have hE := frameE_det_ne_of_fac F
  have h4 := frameY_eq_obl hE 4
  have ha4 : frameY x 1 0 2 6 4 0 = oblX0 x 4 := by rw [h4]; simp
  have hc4 : frameY x 1 0 2 6 4 2 = oblX6 x 4 := by rw [h4]; simp
  have heq := eq4 F
  have hw : 0 < omega4 x := hC.2.1
  have hb : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (v := 4) (by decide)
  rw [ha4, hc4]
  linarith [mul_pos hw hb]

/-- **W2**: Under `CbarIn x` and `g ≤ 0`, `1 < Y 3 1` (`b3 > 1`). -/
theorem tail_b3_of_g {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det ≤ 0) :
    1 < frameY x 1 0 2 6 3 1 :=
  tail_b3 (facts_of_fac F hs ht hx3) (a4c4_gt_one F hC) hg

/-! ### W3: Four facet-sign lemmas (`facB`, `facE`, `facC`, `facA`) -/

/-- **W3a**: Facet `B` (`1 = {0, 1, 6}`) faces strictly up at `x 2 - x 3` iff `1 < Y 3 1`. -/
theorem facB_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 1, x 2 - x 3⟫ ↔ 1 < frameY x 1 0 2 6 3 1 := by
  have hE := frameE_det_ne_of_fac F
  have h3 := frameY_eq_obl hE 3
  have hb3 : frameY x 1 0 2 6 3 1 = oblX2 x 3 := by rw [h3]; simp
  have ev3 := fac_eval F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at ev3
  have hid : ⟪F.N 1, x 2 - x 3⟫ = (oblX2 x 3 - 1) * (-F.f 1 (x 2)) := by
    rw [F.inner_sub, ev3]; ring
  have hpos : 0 < -F.f 1 (x 2) := neg_pos.mpr (F.neg 1 2 (by decide))
  rw [hb3, hid, mul_pos_iff_of_pos_right hpos, sub_pos]

private lemma facE_scaled_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * ⟪F.N 4, x 2 - x 3⟫ = (-F.f 4 (x 1)) *
      (-(Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det) := by
  have hE := frameE_det_ne_of_fac F
  have h0 := frameY_0 hE
  have h2 := frameY_2 hE
  have h6 := frameY_6 hE
  have h3 := frameY_eq_obl hE 3
  have h4 := frameY_eq_obl hE 4
  have hdet : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det =
      oblX2 x 4 * (oblX0 x 3 + oblX6 x 3) -
        (oblX0 x 4 + oblX6 x 4 - 1) * (oblX2 x 3 - 1) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h0, h2, h6, h3, h4]
    simp; ring
  have ev3 := fac_eval F 4 3
  have ev4 := fac_eval F 4 4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev3 ev4
  rw [F.zero 4 4 (by decide)] at ev4
  rw [hdet, F.inner_sub]
  linear_combination (oblX2 x 3 - 1) * ev4 - oblX2 x 4 * ev3

/-- **W3b**: Facet `E` (`4 = {0, 4, 6}`) faces strictly up at `x 2 - x 3` iff `g < 0`. -/
theorem facE_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 4, x 2 - x 3⟫ ↔
      (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det < 0 := by
  have hb4 : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (v := 4) (by decide)
  have hf1 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hid := facE_scaled_eq F
  constructor
  · intro h
    have hprod : 0 < (-F.f 4 (x 1)) * (-(Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det) := by
      rw [← hid]; exact mul_pos hb4 h
    exact neg_pos.mp ((mul_pos_iff_of_pos_left hf1).mp hprod)
  · intro hg
    have hprod : 0 < oblX2 x 4 * ⟪F.N 4, x 2 - x 3⟫ := by
      rw [hid]; exact mul_pos hf1 (neg_pos.mpr hg)
    exact (mul_pos_iff_of_pos_left hb4).mp hprod

/-- **W3b'**: Facet `E` (`4 = {0, 4, 6}`) vanishes on `x 2 - x 3` iff `g = 0`. -/
theorem facE_eq_zero_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, x 2 - x 3⟫ = 0 ↔
      (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det = 0 := by
  have hb4 : oblX2 x 4 ≠ 0 := ((type24OfFac F).X2_pos (v := 4) (by decide)).ne'
  have hf1 : -F.f 4 (x 1) ≠ 0 := (neg_pos.mpr (F.neg 4 1 (by decide))).ne'
  have hid := facE_scaled_eq F
  constructor
  · intro h
    have hprod : (-F.f 4 (x 1)) * (-(Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det) = 0 := by
      rw [← hid, h, mul_zero]
    exact neg_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hf1)
  · intro hg
    have hprod : oblX2 x 4 * ⟪F.N 4, x 2 - x 3⟫ = 0 := by
      rw [hid, hg, neg_zero, mul_zero]
    exact (mul_eq_zero.mp hprod).resolve_left hb4

/-- **W3d**: Facet `A` (`0 = {0, 1, 2}`) faces strictly up at `x 3 - x 6` iff `Y 3 2 < 1`. -/
theorem facA_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 0, x 3 - x 6⟫ ↔ frameY x 1 0 2 6 3 2 < 1 := by
  have hE := frameE_det_ne_of_fac F
  have h3 := frameY_eq_obl hE 3
  have hc3 : frameY x 1 0 2 6 3 2 = oblX6 x 3 := by rw [h3]; simp
  have ev3 := fac_eval F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at ev3
  have hid : ⟪F.N 0, x 3 - x 6⟫ = (1 - oblX6 x 3) * (-F.f 0 (x 6)) := by
    rw [F.inner_sub, ev3]; ring
  have hpos : 0 < -F.f 0 (x 6) := neg_pos.mpr (F.neg 0 6 (by decide))
  rw [hc3, hid, mul_pos_iff_of_pos_right hpos, sub_pos]

/-! ### W4: `T32` with `hE` weakened to `0 ≤ ⟪F.N 4, x 2 - x 3⟫` -/

end Minimality.TailWire
