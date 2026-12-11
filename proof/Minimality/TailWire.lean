module

public import Minimality.TailEVT
public import Minimality.ResidueRows5
public import Minimality.RDispatch24

@[expose] public section

set_option autoImplicit false

/-!
# Tail Wiring (`TailWire.lean`, HT143)

Wires the coherent tail split (`tail_split`) and supporting facet-sign / `b3` / `g = 0` lemmas:
* **W5**: `gap36_of_D32_nonpos`, `tail_split` (from `wire130_Wire130.lean`).
* **W1**: `a4c4_gt_one`: `CbarIn x → 1 < Y 4 0 + Y 4 2`.
* **W2**: `tail_b3_of_g`: `CbarIn x → g ≤ 0 → 1 < Y 3 1`.
* **W3**: `facB_iff`, `facE_iff`, `facE_eq_zero_iff`, `facC_iff`, `facA_iff` (facet functionals as
  positive multiples of frame determinants).
* **W4**: `isRupert_tail_T32_g0`: `isRupert_tail_T32` with `hE` weakened to `0 ≤ ⟪F.N 4, x 2 - x 3⟫`.
-/

namespace Minimality.TailWire

open scoped RealInnerProductSpace
open Finset Filter Topology Minimality Minimality.H21 Minimality.EdgeTilt Minimality.Frame
  Minimality.TailEVT Minimality.T24 Minimality.T24.SAT Minimality.T24.M4
  Minimality.T24.TailCerts Minimality.T24.ResidueRows

/-! ### W5: Dichotomy gap and coherent tail split -/

/-- Dichotomy identity (s120): `⟪x6 - x2, x6 - x3⟫ + ⟪x2 - x6, x2 - x3⟫ = ‖x6 - x2‖²`, so `D32 ≤ 0` gives the
`T36` gap `z2 < z6` at `u = x 6 - x 3` strictly. -/
theorem gap36_of_D32_nonpos {x : Fin 7 → ℝ³} (h26 : x 2 ≠ x 6)
    (hD : ⟪x 2 - x 6, x 2 - x 3⟫ ≤ 0) : ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ := by
  have hpos : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (Ne.symm h26))
  simp only [inner_sub_left, inner_sub_right] at hD hpos ⊢
  linarith [real_inner_comm (x 2) (x 6), real_inner_comm (x 2) (x 3), real_inner_comm (x 6) (x 3)]

/-- **Coherent tail split** (s130).  Hypotheses = the instance literals not yet proved in Lean. -/
theorem tail_split {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    -- T32 (used on D32 > 0): facets B, E (B <-> b3 > 1, E <-> g < 0), ParPair, three gaps on all of F
    (hB : 0 < ⟪F.N 1, x 2 - x 3⟫) (hE : 0 < ⟪F.N 4, x 2 - x 3⟫)
    (hpp32 : ParPairAt (fun i => x (cLink3 i)) (x 2 - x 3) 3 2)
    (g65 : ⟪x 5, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫)
    (g60 : ⟪x 0, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫)
    (g64 : ⟪x 4, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫)
    -- the D32 ≤ 0 piece: T36 data or T63 data (the case split between them is a shape literal)
    (hlow : ⟪x 2 - x 6, x 2 - x 3⟫ ≤ 0 →
      (0 < ⟪F.N 2, x 6 - x 3⟫ ∧ ParPairAt (fun i => x (cLink3 i)) (x 6 - x 3) 1 3 ∧
        ⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧
        ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
      (0 < ⟪F.N 0, x 3 - x 6⟫ ∧ ParPairAt (fun i => x (c63 i)) (x 3 - x 6) 3 2 ∧
        ⟪x 2, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ ∧ ⟪x 4, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ ∧
        ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ ∧ ⟪x 1, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)) :
    IsRupert (univ.image x) := by
  by_cases hD : 0 < ⟪x 2 - x 6, x 2 - x 3⟫
  · have hz2 : ⟪x 6, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫ := by
      rw [inner_sub_left] at hD; linarith
    exact isRupert_tail_T32 F hB hE hpp32 hz2 g65 g60 g64
  · have hD' : ⟪x 2 - x 6, x 2 - x 3⟫ ≤ 0 := not_lt.mp hD
    have h26 : x 2 ≠ x 6 := fun h => by
      have := EdgeViewLink.inj_of_fac24 F h; exact absurd this (by decide)
    rcases hlow hD' with ⟨hC, hpp, h4, h0, h5⟩ | ⟨hA, hpp, h3, h4, h0, h1⟩
    · exact isRupert_tail_T36 F hC hpp h4 h0 h5 (gap36_of_D32_nonpos h26 hD')
    · exact isRupert_tail_T63 F hA hpp h3 h4 h0 h1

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

/-- **W3c**: Facet `C` (`2 = {0, 2, 5}`) faces strictly up at `x 6 - x 3` iff
`0 < det[Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]`. -/
theorem facC_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 2, x 6 - x 3⟫ ↔
      0 < (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det := by
  have hE := frameE_det_ne_of_fac F
  have h0 := frameY_0 hE
  have h2 := frameY_2 hE
  have h6 := frameY_6 hE
  have h3 := frameY_eq_obl hE 3
  have h5 := frameY_eq_obl hE 5
  have hdet : (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det =
      (oblX0 x 5 + oblX2 x 5 - 1) * (oblX6 x 3 - 1) -
        oblX6 x 5 * (oblX0 x 3 + oblX2 x 3) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h0, h2, h6, h3, h5]
    simp; ring
  have ev3 := fac_eval F 2 3
  have ev5 := fac_eval F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev3 ev5
  rw [F.zero 2 5 (by decide)] at ev5
  have hid : oblX6 x 5 * ⟪F.N 2, x 6 - x 3⟫ = (-F.f 2 (x 1)) *
      (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det := by
    rw [hdet, F.inner_sub]
    linear_combination (oblX6 x 3 - 1) * ev5 - oblX6 x 5 * ev3
  have hc5 : 0 < oblX6 x 5 := (type24OfFac F).X6_pos (v := 5) (by decide)
  have hf1 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  constructor
  · intro h
    have hprod : 0 < (-F.f 2 (x 1)) * (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det := by
      rw [← hid]; exact mul_pos hc5 h
    exact (mul_pos_iff_of_pos_left hf1).mp hprod
  · intro h
    have hprod : 0 < oblX6 x 5 * ⟪F.N 2, x 6 - x 3⟫ := by
      rw [hid]; exact mul_pos hf1 h
    exact (mul_pos_iff_of_pos_left hc5).mp hprod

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

/-- **W4**: `isRupert_tail_T32` with `hE` weakened to `0 ≤ ⟪F.N 4, x 2 - x 3⟫` (handles `g = 0`
via `isRupert_edgeView_link_torque_tilt` along `l • (x 6 - x 3) + (x 0 - x 3)`, `l = 1` or `2`). -/
theorem isRupert_tail_T32_g0 {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hB : 0 < ⟪F.N 1, x 2 - x 3⟫)
    (hE : 0 ≤ ⟪F.N 4, x 2 - x 3⟫)
    (hpp : ParPairAt (fun i => x (cLink3 i)) (x 2 - x 3) 3 2)
    (hz2 : ⟪x 6, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫)
    (hz5 : ⟪x 5, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫)
    (hz0 : ⟪x 0, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫)
    (hz4 : ⟪x 4, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫) :
    IsRupert (univ.image x) := by
  by_cases hEpos : 0 < ⟪F.N 4, x 2 - x 3⟫
  · exact isRupert_tail_T32 F hB hEpos hpp hz2 hz5 hz0 hz4
  · have hE0 : ⟪F.N 4, x 2 - x 3⟫ = 0 := le_antisymm (not_lt.mp hEpos) hE
    have hW0 : Wv (x (cLink3 (3 + 1)) - x (cLink3 3)) (x (cLink3 2) - x (cLink3 3)) ≠ 0 :=
      @Wv_ne_zero_of_parPairAt 5 _ (by norm_num) (fun i => x (cLink3 i)) (x 2 - x 3) 3 2 hpp
    have hJp : x 2 ≠ x 3 := fun h => absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)
    obtain ⟨l, hl12, hW⟩ := exists_tilt_Wv_ne hW0 (fun hu h1 h2 =>
      eq_zero_of_perp_edgeFrame F hJp
        (F₁ := 6) (F₂ := 7) (p := 3) (J := 2) (v₁ := 6) (v₂ := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hu h1 h2)
    have hl : 0 < l := by rcases hl12 with rfl | rfl <;> norm_num
    have hE_d : 0 < ⟪F.N 4, l • (x 6 - x 3) + (x 0 - x 3)⟫ := by
      rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
        F.zero 4 6 (by decide), F.zero 4 0 (by decide)]
      nlinarith [F.neg 4 3 (by decide)]
    have hz : DepthSepZ (fun i => ⟪x (cLink3 i), x 2 - x 3⟫) 3 2 := by
      left
      have hval : ((3 - 2 : ZMod 5).val) = 1 := by decide
      rw [hval]
      refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs5 => ?_⟩
      · interval_cases s; push_cast
        · simpa only [show cLink3 (2 + 1) = 2 by decide, show cLink3 2 = 6 by decide] using hz2
      · interval_cases s <;> push_cast
        · simpa only [show cLink3 (2 + 2) = 5 by decide, show cLink3 2 = 6 by decide] using hz5
        · simpa only [show cLink3 (2 + 3) = 0 by decide, show cLink3 2 = 6 by decide] using hz0
        · simpa only [show cLink3 (2 + 4) = 4 by decide, show cLink3 2 = 6 by decide] using hz4
    have hds : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        DepthSepAt (fun i => x (cLink3 i))
          (x 2 - x 3 + ε • (l • (x 6 - x 3) + (x 0 - x 3))) 3 2 :=
      (FaceCircle.ev_parPairAt _ hpp).and (FaceCircle.ev_depthSepZ _ hz) |>.mono fun _ ⟨h1, h2⟩ =>
        depthSepAt_of h1 h2
    refine isRupert_edgeView_link_torque_tilt F (EdgeViewLink.inj_of_fac24 F) (by norm_num)
      inj_cLink3 cyc_cLink3 (F₁ := 6) (F₂ := 7) (p := 3) (J := 2) (v₁ := 6) (v₂ := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl
      (fun t ht => ?_) (fun t ht h6 h7 => ?_) hds hW
    · simp only [ULink3, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inl hB
      · exact Or.inl (by
          rw [F.inner_sub, F.zero 2 2 (by decide), zero_sub]
          exact neg_pos.mpr (F.neg 2 3 (by decide)))
      · exact Or.inr ⟨hE0, hE_d⟩
      · exact Or.inl (by
          rw [F.inner_sub, F.zero 5 2 (by decide), zero_sub]
          exact neg_pos.mpr (F.neg 5 3 (by decide)))
    · simp only [DLink3, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inl (by
          rw [F.inner_sub, F.zero 3 3 (by decide), sub_zero]
          exact F.neg 3 2 (by decide))
      · exact absurd rfl h6
      · exact absurd rfl h7
      · exact Or.inl (by
          rw [F.inner_sub, F.zero 8 3 (by decide), sub_zero]
          exact F.neg 8 2 (by decide))

end Minimality.TailWire

#print axioms Minimality.TailWire.gap36_of_D32_nonpos
#print axioms Minimality.TailWire.tail_split
#print axioms Minimality.TailWire.a4c4_gt_one
#print axioms Minimality.TailWire.tail_b3_of_g
#print axioms Minimality.TailWire.facB_iff
#print axioms Minimality.TailWire.facE_iff
#print axioms Minimality.TailWire.facE_eq_zero_iff
#print axioms Minimality.TailWire.facC_iff
#print axioms Minimality.TailWire.facA_iff
#print axioms Minimality.TailWire.isRupert_tail_T32_g0
