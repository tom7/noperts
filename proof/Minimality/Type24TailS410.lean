/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailHinge

@[expose] public section

/-!
# Type 24 tail certificate for Support 410 (`T89 a3 b0 ha0 ha1`, choice `30`)

Implements the single-triple circuit certificate for **Support 410**
(`0234|02v1x23v6+|+n0x(+n0x-n2)`), closing note choice `30` (`TailCert x 3 0`) on `T ∧ H`:
- All 4 `CUT A` `ρ`-literals (`r34v0, r34v5, r40v3, r40v5`) are discharged from `0 ≤ PhiA Y`.
- All `IDZERO` (2), `S0X` (10), and `T` (`r34v6` via `c3 > 1`, `r40v1` via `b3 + c3 > 1`)
  `ρ`-literals are discharged from `S0xFac`, `CbarIn`, `hg1`, `hg5`, `hx3`.
- Remaining open conditions (`S410Open`): `r34v1`, `r40v6`, the 4 Gram `σ`-literals
  (`g0..g2` + `CUT D` `g3(402)`), strict `(q0, s0)`, and nonnegativity of the circuit
  multipliers for `T89 a3 b0 ha0 ha1` (`c_b0 > 0, c_a3 ≥ 0, c_ha0 ≥ 0, c_ha1 ≥ 0`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.TailS410

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge

/-! ### 1. Cycle, `ρ`, `σ`, and 4-row circuit identity for Support 410 (`T89`) -/

/-- Cycle `0 → 2 → 3 → 4` for `0234|02v1x23v6+|+n0x(+n0x-n2)` (Support 410). -/
def c410 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

theorem c410_inj : Function.Injective c410 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

/-- Consecutive-triple cross products along `c410`. -/
def nu410 (Y : Fin 7 → Fin 3 → ℝ) (j : ZMod 4) : Fin 3 → ℝ :=
  cross3 (Y (c410 (j + 1)) - Y (c410 j)) (Y (c410 (j + 2)) - Y (c410 j))

/-- Symbolic `ρ` for `T89` (`0234|02v1x23v6+|+n0x(+n0x-n2)`, Support 410). -/
def rho410 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (cross3 (Y 2 - Y 0) (Y 1 - Y 0)) (cross3 (Y 3 - Y 2) (Y 6 - Y 2))

/-- Symbolic `σ` for `T89` (`0234|02v1x23v6+|+n0x(+n0x-n2)`, Support 410). -/
def sig410 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (nu410 Y 0) (cross3 (nu410 Y 0) (-(nu410 Y 2)))

private theorem rho410_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0])
    (h2 : Y 2 = ![0, 1, 0]) (h6 : Y 6 = ![0, 0, 1]) :
    rho410 Y = ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [rho410, h0, h1, h2, h6, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring)

/-- Multiplier on `b0` in `T89 a3 b0 ha0 ha1`. -/
def c_b0_410 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Y 3 2 * (Y 3 0 ^ 2 - Y 3 0 + Y 3 1 ^ 2 - Y 3 1 + Y 3 2 ^ 2) *
    (Y 3 0 * Y 4 2 - Y 4 0 * Y 3 2 + Y 3 1 * Y 4 2 - Y 4 1 * Y 3 2 + Y 3 2 - Y 4 2)

/-- Auxiliary vector `w410` satisfying `pivC (rho410 Y) (sig410 Y) + c_b0_410 Y * b0 = symOuter w410 (Y 3 - Y 2)`. -/
def w410 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  let d := Y 3 0 * Y 4 2 - Y 4 0 * Y 3 2 + Y 3 1 * Y 4 2 - Y 4 1 * Y 3 2 + Y 3 2 - Y 4 2
  ![d * (Y 3 0 ^ 2 * Y 3 2 - Y 3 0 * Y 3 1 - Y 3 0 * Y 3 2 + Y 3 1 ^ 2 * Y 3 2 -
      Y 3 1 ^ 2 - Y 3 1 * Y 3 2 + Y 3 1 + Y 3 2 ^ 3 - Y 3 2 ^ 2),
    -d * (Y 3 0 ^ 2 * Y 3 2 - Y 3 0 ^ 2 - Y 3 0 * Y 3 1 - 2 * Y 3 0 * Y 3 2 + 2 * Y 3 0 +
      Y 3 1 ^ 2 * Y 3 2 + Y 3 1 + Y 3 2 ^ 3 - Y 3 2 ^ 2 + Y 3 2 - 1),
    0]

/-- Common positive denominator `detB = d0345(6) > 0` for the `w410` basis expansion. -/
def detB_410 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![-(Y 5 - Y 6), Y 0 - Y 6, Y 4 - Y 6]).det

def c_a3_num_410 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![w410 Y, Y 0 - Y 6, Y 4 - Y 6]).det

def c_ha0_num_410 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![-(Y 5 - Y 6), w410 Y, Y 4 - Y 6]).det

def c_ha1_num_410 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![-(Y 5 - Y 6), Y 0 - Y 6, w410 Y]).det

private theorem det_236_eq (Y : Fin 7 → Fin 3 → ℝ) (w : Fin 7) :
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det =
      (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y w - Y 6]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring

private theorem level0_nonpos_of_not_lexPosL {r : Fin 2 → ℝ} (h : ¬ LexPosL r) : r 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  exact h ⟨0, fun l' hl' => absurd hl' (by simp), hlt⟩

private theorem level0_nonneg_of_lexPosL {r : Fin 2 → ℝ} (h : LexPosL r) : 0 ≤ r 0 := by
  obtain ⟨l, hl0, hlpos⟩ := h
  fin_cases l
  · exact hlpos.le
  · exact (hl0 0 (by decide)).ge

private theorem zmod4_add1 :
    ((0 : ZMod 4) + 1 = 1) ∧ ((1 : ZMod 4) + 1 = 2) ∧
      ((2 : ZMod 4) + 1 = 3) ∧ ((3 : ZMod 4) + 1 = 0) := by decide

private theorem zmod4_add2 :
    ((0 : ZMod 4) + 2 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧
      ((2 : ZMod 4) + 2 = 0) ∧ ((3 : ZMod 4) + 2 = 1) := by decide

private theorem zc4 (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))

private theorem c410_eval :
    (c410 0 = 0) ∧ (c410 1 = 2) ∧ (c410 2 = 3) ∧ (c410 3 = 4) := by decide

/-- Exact 4-row circuit identity for `T89 a3 b0 ha0 ha1` (`0 < detB_410 Y` on `S0xFac`). -/
theorem circuit410_id {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : Fin 3) :
    let Y := frameY x 1 0 2 6
    detB_410 Y * pivC (rho410 Y) (sig410 Y) a b +
      c_a3_num_410 Y * rowL1_note x 1 0 2 6 3 0 a b +
      (detB_410 Y * c_b0_410 Y) * rowL2_note x 1 0 2 6 0 0 a b -
      c_ha0_num_410 Y * rowL1_note x 1 0 2 6 0 0 a b -
      c_ha1_num_410 Y * rowL1_note x 1 0 2 6 1 0 a b = 0 := by
  intro Y
  have hY0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have hY1 : Y 1 = ![0, 0, 0] := frameY_1
  have hY2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have hY6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have h1 : ∀ a' b' : Fin 3,
      pivC (rho410 Y) (sig410 Y) a' b' + c_b0_410 Y * rowL2_note x 1 0 2 6 0 0 a' b' =
        symOuter (w410 Y) (Y 3 - Y 2) a' b' := by
    intro a' b'
    change pivC (rho410 Y) (sig410 Y) a' b' +
        c_b0_410 Y * symOuter (Y 2 - Y 0) (Y 6 - Y 3) a' b' =
      symOuter (w410 Y) (Y 3 - Y 2) a' b'
    rw [rho410_eq Y hY0 hY1 hY2 hY6]
    have hsig_eq : sig410 Y =
        cross3 (cross3 (Y 2 - Y 0) (Y 3 - Y 0))
          (cross3 (cross3 (Y 2 - Y 0) (Y 3 - Y 0))
            (-(cross3 (Y 4 - Y 3) (Y 0 - Y 3)))) := rfl
    rw [hsig_eq, hY0, hY2, hY6]
    rcases (by omega : a' = 0 ∨ a' = 1 ∨ a' = 2) with rfl | rfl | rfl <;>
      rcases (by omega : b' = 0 ∨ b' = 1 ∨ b' = 2) with rfl | rfl | rfl <;>
      (simp only [pivC, symOuter, c_b0_410, w410, cross3,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
         Pi.sub_apply, Pi.neg_apply]; ring)
  have h2 : detB_410 Y • w410 Y =
      -(c_a3_num_410 Y • (Y 5 - Y 6)) + c_ha0_num_410 Y • (Y 0 - Y 6) +
        c_ha1_num_410 Y • (Y 4 - Y 6) := by
    ext c
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
      (simp only [detB_410, c_a3_num_410, c_ha0_num_410, c_ha1_num_410, Matrix.det_fin_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring)
  have hw := h1 a b
  have h2a := congrArg (fun v => v a) h2
  have h2b := congrArg (fun v => v b) h2
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at h2a h2b
  have hsym : detB_410 Y * symOuter (w410 Y) (Y 3 - Y 2) a b =
      -(c_a3_num_410 Y * rowL1_note x 1 0 2 6 3 0 a b) +
      c_ha0_num_410 Y * rowL1_note x 1 0 2 6 0 0 a b +
      c_ha1_num_410 Y * rowL1_note x 1 0 2 6 1 0 a b := by
    simp only [rowL1_note, rowsL1_lex, symOuter, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]
    linear_combination ((Y 3 b - Y 2 b) * h2a + (Y 3 a - Y 2 a) * h2b) / 2
  linear_combination detB_410 Y * hw + hsym

private theorem pairG_pivC_pos_of_circuit410 {x : Fin 7 → ℝ³} (ρ σ : Fin 3 → ℝ)
    (Ra3 Rb0 Rha0 Rha1 : Fin 3 → Fin 3 → ℝ)
    (d ca3 cb0 cha0 cha1 : ℝ) (hd : 0 < d) (hca3 : 0 ≤ ca3) (hcb0 : 0 < cb0)
    (hcha0 : 0 ≤ cha0) (hcha1 : 0 ≤ cha1)
    (hid : ∀ a b : Fin 3, d * pivC ρ σ a b + ca3 * Ra3 a b + (d * cb0) * Rb0 a b -
      cha0 * Rha0 a b - cha1 * Rha1 a b = 0)
    (ha3 : pairG (frameGram x 1 0 2 6) Ra3 ≤ 0)
    (hb0 : pairG (frameGram x 1 0 2 6) Rb0 < 0)
    (hha0 : 0 ≤ pairG (frameGram x 1 0 2 6) Rha0)
    (hha1 : 0 ≤ pairG (frameGram x 1 0 2 6) Rha1) :
    0 < pairG (frameGram x 1 0 2 6) (pivC ρ σ) := by
  have hsum : d * pairG (frameGram x 1 0 2 6) (pivC ρ σ) +
      ca3 * pairG (frameGram x 1 0 2 6) Ra3 +
      (d * cb0) * pairG (frameGram x 1 0 2 6) Rb0 -
      cha0 * pairG (frameGram x 1 0 2 6) Rha0 -
      cha1 * pairG (frameGram x 1 0 2 6) Rha1 = 0 := by
    simp only [pairG, Fin.sum_univ_three]
    have e00 := hid 0 0; have e01 := hid 0 1; have e02 := hid 0 2
    have e10 := hid 1 0; have e11 := hid 1 1; have e12 := hid 1 2
    have e20 := hid 2 0; have e21 := hid 2 1; have e22 := hid 2 2
    linear_combination frameGram x 1 0 2 6 0 0 * e00 + frameGram x 1 0 2 6 0 1 * e01 +
      frameGram x 1 0 2 6 0 2 * e02 + frameGram x 1 0 2 6 1 0 * e10 +
      frameGram x 1 0 2 6 1 1 * e11 + frameGram x 1 0 2 6 1 2 * e12 +
      frameGram x 1 0 2 6 2 0 * e20 + frameGram x 1 0 2 6 2 1 * e21 +
      frameGram x 1 0 2 6 2 2 * e22
  have hneg : (d * cb0) * pairG (frameGram x 1 0 2 6) Rb0 < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hd hcb0) hb0
  have h1 : ca3 * pairG (frameGram x 1 0 2 6) Ra3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hca3 ha3
  have h2 : 0 ≤ cha0 * pairG (frameGram x 1 0 2 6) Rha0 := mul_nonneg hcha0 hha0
  have h3 : 0 ≤ cha1 * pairG (frameGram x 1 0 2 6) Rha1 := mul_nonneg hcha1 hha1
  nlinarith

/-! ### 2. `CUT A` from `0 ≤ PhiA Y` and `S410Open` -/

/-- All 4 `CUT A` `ρ`-literals (`r34v0, r34v5, r40v3, r40v5` for `rho = 012 ∧ 236`) follow from
`0 ≤ PhiA Y` (`H`). -/
theorem cutA_of_PhiA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    0 ≤ (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, rho410 Y]).det ∧
    0 ≤ (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, rho410 Y]).det ∧
    0 ≤ (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rho410 Y]).det ∧
    0 ≤ (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rho410 Y]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    linarith
  have hst1 := s_add_t_gt_one F hx3
  have id1 : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, rho410 Y]).det = t * PhiA Y := by
    rw [rho410_eq Y Y0 Y1 Y2 Y6]
    dsimp only [PhiA]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, h3c]
    rw [Y0, Y1, Y2, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have id2 : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, rho410 Y]).det = (s + t - 1) * PhiA Y := by
    rw [rho410_eq Y Y0 Y1 Y2 Y6]
    dsimp only [PhiA]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, h3c]
    rw [Y0, Y1, Y2, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have id3 : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rho410 Y]).det = t * PhiA Y := by
    rw [rho410_eq Y Y0 Y1 Y2 Y6]
    dsimp only [PhiA]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, h3c]
    rw [Y0, Y1, Y2, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have id4 : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rho410 Y]).det = PhiA Y := by
    rw [rho410_eq Y Y0 Y1 Y2 Y6]
    dsimp only [PhiA]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, h3c]
    rw [Y0, Y1, Y2, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [id1]; exact mul_nonneg ht.le hPhiA
  · rw [id2]; exact mul_nonneg hst1.le hPhiA
  · rw [id3]; exact mul_nonneg ht.le hPhiA
  · rw [id4]; exact hPhiA

/-- Remaining open conditions for `T89 a3 b0 ha0 ha1` (Support 410) on `T ∧ H`:
- the 2 `SAMP` `ρ`-literals `r34v1`, `r40v6`,
- the 4 Gram `σ`-literals `g0(023), g1(234), g2(340), g3(402)` (`g3` = `CUT D`),
- strict `(q0, s0)` witnesses,
- nonnegativity of the `T89 a3 b0 ha0 ha1` circuit multipliers (`c_b0 > 0, c_a3 ≥ 0, c_ha0 ≥ 0, c_ha1 ≥ 0`). -/
def S410Open (Y : Fin 7 → Fin 3 → ℝ) (q0 s0 : Fin 3 → ℝ) : Prop :=
  0 ≤ (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho410 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho410 Y]).det ∧
  (∀ i : ZMod 4, 0 ≤ RimCell.omega (sig410 Y) (Y (c410 (i + 1)) - Y (c410 i))
    (Y (c410 (i + 2)) - Y (c410 i))) ∧
  (∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c410 i → w ≠ c410 (i + 1) →
    0 < (Matrix.of ![Y (c410 (i + 1)) - Y (c410 i), Y w - Y (c410 i), q0]).det) ∧
  (∀ i : ZMod 4, 0 < RimCell.omega s0 (Y (c410 (i + 1)) - Y (c410 i))
    (Y (c410 (i + 2)) - Y (c410 i))) ∧
  0 < c_b0_410 Y ∧ 0 ≤ c_a3_num_410 Y ∧ 0 ≤ c_ha0_num_410 Y ∧ 0 ≤ c_ha1_num_410 Y

private theorem zw7 (w : Fin 7) :
    w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by
  fin_cases w <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

theorem pivValid_410_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (q0 s0 : Fin 3 → ℝ) (hopen : S410Open (frameY x 1 0 2 6) q0 s0) :
    PivValid (frameY x 1 0 2 6) c410 (rho410 (frameY x 1 0 2 6))
      (sig410 (frameY x 1 0 2 6)) q0 s0 := by
  let Y := frameY x 1 0 2 6
  obtain ⟨hr34v1, hr40v6, hsig, hq0, hs0, _⟩ := hopen
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have hbc3 : 1 < Y 3 1 + Y 3 2 := by
    have hb3 : 0 < Y 3 1 := coord_pos_1 F 3 (Or.inl rfl)
    linarith
  have hcA := cutA_of_PhiA F ht hx3 hPhiA
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hc4 : 0 < Y 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det :=
    det_236_eq Y 4 ▸ det_236_w_pos F 4 (by decide)
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
    det_236_eq Y 5 ▸ det_236_w_pos F 5 (by decide)
  have hr02 : ∀ w : Fin 7, 0 ≤ Y w 2 →
      0 ≤ (Matrix.of ![Y 2 - Y 0, Y w - Y 0, rho410 Y]).det := fun w hw => by
    rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    nlinarith
  have hr23 : ∀ w : Fin 7, 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det →
      0 ≤ (Matrix.of ![Y 3 - Y 2, Y w - Y 2, rho410 Y]).det := fun w hw => by
    rw [rho410_eq Y Y0 Y1 Y2 Y6]
    have hid : (Matrix.of ![Y 3 - Y 2, Y w - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
      rw [Y2, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hw
  refine ⟨?_, hq0, hsig, hs0⟩
  intro i w hw0 hw1
  change 0 ≤ (Matrix.of ![Y (c410 (i + 1)) - Y (c410 i), Y w - Y (c410 i), rho410 Y]).det
  rcases zc4 i with rfl | rfl | rfl | rfl <;>
    simp only [zmod4_add1, c410_eval] at hw0 hw1 ⊢ <;>
    rcases zw7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hw0
  · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y2]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
  · exact absurd rfl hw1
  · exact hr02 3 (by linarith)
  · exact hr02 4 hc4.le
  · exact hr02 5 hc5.le
  · exact hr02 6 (by rw [Y6]; simp)
  · exact hr23 0 (det_236_eq Y 0 ▸ (det_236_w_pos F 0 (by decide)).le)
  · exact hr23 1 (det_236_eq Y 1 ▸ (det_236_w_pos F 1 (by decide)).le)
  · exact absurd rfl hw0
  · exact absurd rfl hw1
  · exact hr23 4 hd236_4.le
  · exact hr23 5 hd236_5.le
  · exact hr23 6 (by simp [Matrix.det_fin_three]; ring_nf; exact le_rfl)
  · exact hcA.1
  · exact hr34v1
  · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y2]
    have hid : (Matrix.of ![Y 4 - Y 3, ![0, 1, 0] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
  · exact absurd rfl hw0
  · exact absurd rfl hw1
  · exact hcA.2.1
  · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y6]
    have hid : (Matrix.of ![Y 4 - Y 3, ![0, 0, 1] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
  · exact absurd rfl hw1
  · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  · exact hcA.2.2.1
  · exact absurd rfl hw0
  · exact hcA.2.2.2
  · exact hr40v6

/-- **Corollary `tailCert_30_of_TH`:** discharges `TailCert x 3 0` (note choice `30`) on `T ∧ H`
modulo `S410Open` and the `dd ≥ 1` tie fallback `htie : pairG G (b0, 0) = 0 → IsRupert (univ.image x)`. -/
theorem tailCert_30_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (q0 s0 : Fin 3 → ℝ) (hopen : S410Open (frameY x 1 0 2 6) q0 s0)
    (htie : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 3 0 := by
  intro hE _ hhold1 _ hfail1 hfail2
  have hb0_le : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL hfail2
  rcases lt_or_eq_of_le hb0_le with hb0_lt | hb0_eq
  · have ha3_le : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 3 0) ≤ 0 :=
      level0_nonpos_of_not_lexPosL hfail1
    have hha0 : 0 ≤ pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) :=
      level0_nonneg_of_lexPosL (hhold1 0 (by decide))
    have hha1 : 0 ≤ pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 1 0) :=
      level0_nonneg_of_lexPosL (hhold1 1 (by decide))
    have hdB : 0 < detB_410 (frameY x 1 0 2 6) := by
      have h0 := d0345_pos F 6 (Or.inr (Or.inr rfl))
      have heq : detB_410 (frameY x 1 0 2 6) =
          (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
            frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
            frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det := by
        simp only [detB_410, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.neg_apply]; ring
      rw [heq]; exact h0
    have hopen' := hopen
    obtain ⟨_, _, _, _, _, hcb0, hca3, hcha0, hcha1⟩ := hopen
    have hpivG := pairG_pivC_pos_of_circuit410 (rho410 (frameY x 1 0 2 6))
      (sig410 (frameY x 1 0 2 6)) (rowL1_note x 1 0 2 6 3 0) (rowL2_note x 1 0 2 6 0 0)
      (rowL1_note x 1 0 2 6 0 0) (rowL1_note x 1 0 2 6 1 0)
      (detB_410 (frameY x 1 0 2 6)) (c_a3_num_410 (frameY x 1 0 2 6))
      (c_b0_410 (frameY x 1 0 2 6)) (c_ha0_num_410 (frameY x 1 0 2 6))
      (c_ha1_num_410 (frameY x 1 0 2 6)) hdB hca3 hcb0 hcha0 hcha1
      (circuit410_id hE) ha3_le hb0_lt hha0 hha1
    have hpiv := pivValid_410_of_TH F hC ht hx3 hg5 hPhiA q0 s0 hopen'
    exact pivLeaf_poly x 1 0 2 6 hE (EdgeViewLink.inj_of_fac24 F) (k := 4) (by norm_num)
      c410 c410_inj (rho410 (frameY x 1 0 2 6)) (sig410 (frameY x 1 0 2 6)) q0 s0
      hpiv.1 hpiv.2.1 hpiv.2.2.1 hpiv.2.2.2 hpivG
  · exact htie hb0_eq

noncomputable def strictPerturb {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → (Fin 3 → ℝ) → ℝ) (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  u + ((1 : ℝ) / 2 * (S.inf' hS (fun a =>
    if 0 < f a u ∧ f a v < 0 then f a u / (-f a v) else 1))) • v

theorem strictPerturb_pos {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → (Fin 3 → ℝ) → ℝ)
    (hlin : ∀ a w1 w2 c, f a (w1 + c • w2) = f a w1 + c * f a w2)
    (u v : Fin 3 → ℝ)
    (hnn : ∀ a ∈ S, 0 ≤ f a u)
    (hpos : ∀ a ∈ S, f a u = 0 → 0 < f a v) :
    ∀ a ∈ S, 0 < f a (strictPerturb S hS f u v) := by
  classical
  let g : α → ℝ := fun a => if 0 < f a u ∧ f a v < 0 then f a u / (-f a v) else 1
  have hg_pos : ∀ a ∈ S, 0 < g a := fun a _ => by
    dsimp only [g]
    split_ifs with h
    · exact div_pos h.1 (neg_pos.mpr h.2)
    · exact one_pos
  have hinf_pos : 0 < S.inf' hS g := (Finset.lt_inf'_iff hS).mpr hg_pos
  let eps : ℝ := (1 : ℝ) / 2 * S.inf' hS g
  have heps_pos : 0 < eps := mul_pos (by norm_num) hinf_pos
  intro a ha
  change 0 < f a (u + eps • v)
  rw [hlin]
  have hau := hnn a ha
  rcases eq_or_lt_of_le hau with hu0 | hu_pos
  · rw [← hu0, zero_add]
    exact mul_pos heps_pos (hpos a ha hu0.symm)
  · by_cases hv_neg : f a v < 0
    · have hle : eps ≤ f a u / (-f a v) := by
        have hinf_le : S.inf' hS g ≤ g a := Finset.inf'_le g ha
        have hga : g a = f a u / (-f a v) := by dsimp only [g]; exact ite_eq_left ⟨hu_pos, hv_neg⟩
        have hga_pos : 0 < f a u / (-f a v) := div_pos hu_pos (neg_pos.mpr hv_neg)
        dsimp only [eps]
        nlinarith
      have hneg_pos : 0 < -f a v := neg_pos.mpr hv_neg
      have hmul : eps * (-f a v) ≤ f a u := (le_div_iff₀ hneg_pos).mp hle
      have hhalf : eps * (-f a v) < f a u := by
        have hinf_le : S.inf' hS g ≤ g a := Finset.inf'_le g ha
        have hga : g a = f a u / (-f a v) := by dsimp only [g]; exact ite_eq_left ⟨hu_pos, hv_neg⟩
        have hlt : eps < f a u / (-f a v) := by dsimp only [eps]; linarith
        exact (lt_div_iff₀ hneg_pos).mp hlt
      linarith
    · push Not at hv_neg
      exact add_pos_of_pos_of_nonneg hu_pos (mul_nonneg heps_pos.le hv_neg)

private theorem det_edge_lin {m : ℕ} (Y : Fin 7 → Fin 3 → ℝ) (c : ZMod m → Fin 7)
    (i : ZMod m) (w : Fin 7) (w1 w2 : Fin 3 → ℝ) (k : ℝ) :
    (Matrix.of ![Y (c (i + 1)) - Y (c i), Y w - Y (c i), w1 + k • w2]).det =
      (Matrix.of ![Y (c (i + 1)) - Y (c i), Y w - Y (c i), w1]).det +
      k * (Matrix.of ![Y (c (i + 1)) - Y (c i), Y w - Y (c i), w2]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem omega_edge_lin {m : ℕ} (Y : Fin 7 → Fin 3 → ℝ) (c : ZMod m → Fin 7)
    (i : ZMod m) (w1 w2 : Fin 3 → ℝ) (k : ℝ) :
    RimCell.omega (w1 + k • w2) (Y (c (i + 1)) - Y (c i)) (Y (c (i + 2)) - Y (c i)) =
      RimCell.omega w1 (Y (c (i + 1)) - Y (c i)) (Y (c (i + 2)) - Y (c i)) +
      k * RimCell.omega w2 (Y (c (i + 1)) - Y (c i)) (Y (c (i + 2)) - Y (c i)) := by
  simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

def qPairs410 : Finset (ZMod 4 × Fin 7) :=
  Finset.filter (fun p : ZMod 4 × Fin 7 => p.2 ≠ c410 p.1 ∧ p.2 ≠ c410 (p.1 + 1)) Finset.univ

theorem qPairs410_ne : qPairs410.Nonempty := ⟨(0, 1), by decide⟩

/-- Explicit strict perturbation witness `q0` for Support 410 (`T89`). -/
noncomputable def q0_410_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  strictPerturb qPairs410 qPairs410_ne
    (fun p v => (Matrix.of ![Y (c410 (p.1 + 1)) - Y (c410 p.1), Y p.2 - Y (c410 p.1), v]).det)
    (rho410 Y) (Y 4 - Y 2)

/-- Explicit strict perturbation witness `s0` for Support 410 (`T89`). -/
noncomputable def s0_410_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  strictPerturb Finset.univ ⟨0, Finset.mem_univ _⟩
    (fun j v => RimCell.omega v (Y (c410 (j + 1)) - Y (c410 j)) (Y (c410 (j + 2)) - Y (c410 j)))
    (sig410 Y) (Y 0 - Y 6)

/-- The `S410` literals that do not follow purely from `T ∧ H` (`g1(234)` of `sig410`,
`CUT D` `g3(402)` of `sig410`, and `c_a3_num_410, c_ha0_num_410, c_ha1_num_410`). -/
def S410Samp (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  0 ≤ RimCell.omega (sig410 Y) (Y 3 - Y 2) (Y 4 - Y 2) ∧
  0 ≤ RimCell.omega (sig410 Y) (Y 0 - Y 4) (Y 2 - Y 4) ∧
  0 ≤ c_a3_num_410 Y ∧
  0 ≤ c_ha0_num_410 Y ∧
  0 ≤ c_ha1_num_410 Y

theorem r34v1_pos_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) :
    0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3,
      rho410 (frameY x 1 0 2 6)]).det := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := fun k => by
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  have hb3 : 0 < Y 3 1 := coord_pos_1 F 3 (Or.inl rfl)
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have hc4 : 0 < Y 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hs1 : 1 ≤ s := s_ge_one F hC hs ht hx3 hg5 hg6
  have hid : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho410 Y]).det =
      t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2) := by
    rw [rho410_eq Y Y0 Y1 Y2 Y6]; dsimp only [PhiA]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1, Y2, Y6]; ring
  have hc34 : 0 < Y 3 2 - Y 4 2 := by
    have h0 : Y 3 2 - Y 4 2 = (s - 1) * Y 4 2 + t * Y 5 2 := by
      have := h3c 2; rw [Y0] at this; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at this; linarith
    rw [h0]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hc4.le) (mul_pos ht hc5)
  rw [hid]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le hPhiA) (mul_pos (by linarith) hc34)

theorem r40v6_pos_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) :
    0 < (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4,
      rho410 (frameY x 1 0 2 6)]).det := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have hg1' := g1_det_nonneg F hg1
  have hd046_2 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det < 0 :=
    d046_neg F 2 (Or.inr (Or.inl rfl))
  have hid : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho410 Y]).det =
      (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
      Y 3 2 * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) := by
    rw [rho410_eq Y Y0 Y1 Y2 Y6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y2, Y6]; ring
  rw [hid]
  exact add_pos_of_nonneg_of_pos hg1' (mul_pos (lt_trans zero_lt_one hc3) (by linarith))

theorem c_b0_410_pos_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) :
    0 < c_b0_410 (frameY x 1 0 2 6) := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := fun k => by
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hq : 0 < Y 3 0 ^ 2 - Y 3 0 + Y 3 1 ^ 2 - Y 3 1 + Y 3 2 ^ 2 := by
    have hsq : Y 3 0 ^ 2 - Y 3 0 + Y 3 1 ^ 2 - Y 3 1 + Y 3 2 ^ 2 =
        (Y 3 0 - 1 / 2) ^ 2 + (Y 3 1 - 1 / 2) ^ 2 + (Y 3 2 ^ 2 - 1 / 2) := by ring
    rw [hsq]
    have h1 : 0 ≤ (Y 3 0 - 1 / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (Y 3 1 - 1 / 2) ^ 2 := sq_nonneg _
    have h3 : 0 < Y 3 2 ^ 2 - 1 / 2 := by nlinarith
    linarith
  have hd025_4 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det < 0 := by
    have h1 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det < 0 := by
      rw [Y0, Y1, Y2]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
    have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 2 0 2 5 1 4 0
      (by decide) (by decide) (by decide)
    rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero] at hcr
    have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have hf4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    nlinarith
  have hlin_id : Y 3 0 * Y 4 2 - Y 4 0 * Y 3 2 + Y 3 1 * Y 4 2 - Y 4 1 * Y 3 2 + Y 3 2 - Y 4 2 =
      t * (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y2]; ring
  dsimp only [c_b0_410]
  rw [hlin_id]
  exact mul_pos (mul_pos (lt_trans zero_lt_one hc3) hq) (mul_pos ht (by linarith))

/-- Discharges `S410Open` on `T ∧ H` modulo `S410Samp`. -/
theorem s410Open_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (hsamp : S410Samp (frameY x 1 0 2 6)) :
    S410Open (frameY x 1 0 2 6) (q0_410_TH (frameY x 1 0 2 6)) (s0_410_TH (frameY x 1 0 2 6)) := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := fun k => by
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  have hr34v1 := r34v1_pos_of_TH F hC hs ht hx3 hg5 hg6 hPhiA
  have hr40v6 := r40v6_pos_of_TH F hC hg1 hg5
  have hcb0 := c_b0_410_pos_of_TH F hC ht hx3 hg5
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hb3 : 0 < Y 3 1 := coord_pos_1 F 3 (Or.inl rfl)
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have hc4 : 0 < Y 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hst1 := s_add_t_gt_one F hx3
  have hcA := cutA_of_PhiA F ht hx3 hPhiA
  have hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det :=
    det_236_eq Y 0 ▸ det_236_w_pos F 0 (by decide)
  have hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det :=
    det_236_eq Y 1 ▸ det_236_w_pos F 1 (by decide)
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det :=
    det_236_eq Y 4 ▸ det_236_w_pos F 4 (by decide)
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
    det_236_eq Y 5 ▸ det_236_w_pos F 5 (by decide)
  have hd0345_2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det :=
    d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hd046_2 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det < 0 :=
    d046_neg F 2 (Or.inr (Or.inl rfl))
  have hsig : ∀ i : ZMod 4, 0 ≤ RimCell.omega (sig410 Y) (Y (c410 (i + 1)) - Y (c410 i))
      (Y (c410 (i + 2)) - Y (c410 i)) := by
    intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      simp only [zmod4_add1, zmod4_add2, c410_eval]
    · have horth : ∀ u v b : Fin 3 → ℝ, RimCell.omega (cross3 (cross3 u v) b) u v = 0 := fun u v b => by
        simp only [cross3, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      change 0 ≤ RimCell.omega (cross3 (cross3 (Y 2 - Y 0) (Y 3 - Y 0)) _) (Y 2 - Y 0) (Y 3 - Y 0)
      rw [horth]
    · exact hsamp.1
    · have hlag : ∀ a u v : Fin 3 → ℝ,
          RimCell.omega (cross3 a (cross3 a (-cross3 u v))) u v =
          (cross3 a (cross3 u v) 0) ^ 2 + (cross3 a (cross3 u v) 1) ^ 2 +
          (cross3 a (cross3 u v) 2) ^ 2 := fun a u v => by
        simp only [cross3, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply]; ring
      change 0 ≤ RimCell.omega (cross3 (cross3 (Y 2 - Y 0) (Y 3 - Y 0))
        (cross3 (cross3 (Y 2 - Y 0) (Y 3 - Y 0)) (-cross3 (Y 4 - Y 3) (Y 0 - Y 3)))) (Y 4 - Y 3) (Y 0 - Y 3)
      rw [hlag]; exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    · exact hsamp.2.1
  have hq0 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c410 i → w ≠ c410 (i + 1) →
      0 < (Matrix.of ![Y (c410 (i + 1)) - Y (c410 i), Y w - Y (c410 i), q0_410_TH Y]).det := by
    intro i w hw0 hw1
    have hmem : (i, w) ∈ qPairs410 := by
      simp only [qPairs410, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hw0, hw1⟩
    refine strictPerturb_pos qPairs410 qPairs410_ne
      (fun p v => (Matrix.of ![Y (c410 (p.1 + 1)) - Y (c410 p.1), Y p.2 - Y (c410 p.1), v]).det)
      (fun p w1 w2 c => det_edge_lin Y c410 p.1 p.2 w1 w2 c)
      (rho410 Y) (Y 4 - Y 2)
      (fun p hp => by
        simp only [qPairs410, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨j, u⟩
        have h1 := hp.1; have h2 := hp.2
        rcases zc4 j with rfl | rfl | rfl | rfl <;>
          simp only [zmod4_add1, c410_eval] at h1 h2 ⊢ <;>
          rcases zw7 u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl h1
        · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y2]; simp only [Matrix.det_fin_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
        · exact absurd rfl h2
        · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2]; simp only [Matrix.det_fin_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2]; simp only [Matrix.det_fin_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2]; simp only [Matrix.det_fin_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2, Y6]; simp only [Matrix.det_fin_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
        · rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_nonneg (by linarith) hd236_0.le
        · rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_nonneg (by linarith) hd236_1.le
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
        · rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_nonneg (by linarith) hd236_5.le
        · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y2, Y6]; simp only [Matrix.det_fin_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
        · exact hcA.1
        · exact hr34v1.le
        · rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exact hcA.2.1
        · rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
        · exact absurd rfl h2
        · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y1]; simp only [Matrix.det_fin_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2]; simp only [Matrix.det_fin_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · exact hcA.2.2.1
        · exact absurd rfl h1
        · exact hcA.2.2.2
        · exact hr40v6.le)
      (fun p hp hz => by
        simp only [qPairs410, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨j, u⟩
        have h1 := hp.1; have h2 := hp.2
        rcases zc4 j with rfl | rfl | rfl | rfl <;>
          simp only [zmod4_add1, c410_eval] at h1 h2 hz ⊢ <;>
          rcases zw7 u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl h1
        · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2]; linarith
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_0
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_1
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det =
              (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := rfl
          exact hd236_4
        · have hid : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 4 - Y 2]).det =
              t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos ht hd0345_2
        · exact absurd hz (ne_of_gt hr34v1)
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exact absurd rfl h1
        · exact absurd rfl h2
        · have hid : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, Y 4 - Y 2]).det =
              (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos hst1 hd0345_2
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho410_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · have hid : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, Y 4 - Y 2]).det =
              t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos ht hd0345_2
        · exact absurd rfl h1
        · have hid : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, Y 4 - Y 2]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact hd0345_2
        · exact absurd hz (ne_of_gt hr40v6))
      (i, w) hmem
  have hs0 : ∀ i : ZMod 4, 0 < RimCell.omega (s0_410_TH Y) (Y (c410 (i + 1)) - Y (c410 i))
      (Y (c410 (i + 2)) - Y (c410 i)) := by
    intro i
    refine strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
      (fun j v => RimCell.omega v (Y (c410 (j + 1)) - Y (c410 j)) (Y (c410 (j + 2)) - Y (c410 j)))
      (fun j w1 w2 c => omega_edge_lin Y c410 j w1 w2 c)
      (sig410 Y) (Y 0 - Y 6) (fun j _ => hsig j)
      (fun j _ hz => by
        rcases zc4 j with rfl | rfl | rfl | rfl <;>
          simp only [zmod4_add1, zmod4_add2, c410_eval] at hz ⊢
        · have hid : RimCell.omega (Y 0 - Y 6) (Y 2 - Y 0) (Y 3 - Y 0) =
              (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact hd236_0
        · have hid : RimCell.omega (Y 0 - Y 6) (Y 3 - Y 2) (Y 4 - Y 2) =
              (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det +
              (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          have hg1' := g1_det_nonneg F hg1
          rw [hid]; exact add_pos_of_pos_of_nonneg hd236_0 hg1'
        · exfalso; apply ne_of_gt _ hz
          have hlag : ∀ a u v : Fin 3 → ℝ,
              RimCell.omega (cross3 a (cross3 a (-cross3 u v))) u v =
              (cross3 a (cross3 u v) 0) ^ 2 + (cross3 a (cross3 u v) 1) ^ 2 +
              (cross3 a (cross3 u v) 2) ^ 2 := fun a u v => by
            simp only [cross3, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply]; ring
          have h2eq : cross3 (cross3 (Y 2 - Y 0) (Y 3 - Y 0)) (cross3 (Y 4 - Y 3) (Y 0 - Y 3)) 2 =
              (Y 3 2 - Y 0 2) * (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 4 - Y 0]).det := by
            simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          have hd0234 : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 4 - Y 0]).det < 0 := by
            have h1 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det < 0 := by
              rw [Y0, Y1, Y2]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
            have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 2 0 2 5 1 4 0
              (by decide) (by decide) (by decide)
            rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero] at hcr
            have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
            have hf4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
            have hd025_4 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det < 0 := by nlinarith
            have heq : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 4 - Y 0]).det =
                t * (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det := by
              simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
            rw [heq]; exact mul_neg_of_pos_of_neg ht hd025_4
          have hz2 : cross3 (cross3 (Y 2 - Y 0) (Y 3 - Y 0)) (cross3 (Y 4 - Y 3) (Y 0 - Y 3)) 2 ≠ 0 := by
            rw [h2eq]
            have h302 : Y 3 2 - Y 0 2 ≠ 0 := by
              rw [Y0]; simp only [Matrix.cons_val, sub_zero]; linarith
            exact mul_ne_zero h302 hd0234.ne
          change 0 < RimCell.omega (cross3 (cross3 (Y 2 - Y 0) (Y 3 - Y 0))
            (cross3 (cross3 (Y 2 - Y 0) (Y 3 - Y 0)) (-cross3 (Y 4 - Y 3) (Y 0 - Y 3)))) (Y 4 - Y 3) (Y 0 - Y 3)
          rw [hlag]
          exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero hz2)
        · have hid : RimCell.omega (Y 0 - Y 6) (Y 0 - Y 4) (Y 2 - Y 4) =
              -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; linarith)
      i (Finset.mem_univ _)
  exact ⟨hr34v1.le, hr40v6.le, hsig, hq0, hs0, hcb0, hsamp.2.2.1, hsamp.2.2.2.1, hsamp.2.2.2.2⟩

/-- Discharges `TailCert x 3 0` on `T ∧ H` modulo `S410Samp` and `htie`. -/
theorem tailCert_30_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (hsamp : S410Samp (frameY x 1 0 2 6))
    (htie : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 3 0 :=
  tailCert_30_of_TH F hC ht hx3 hg5 hPhiA
    (q0_410_TH (frameY x 1 0 2 6)) (s0_410_TH (frameY x 1 0 2 6))
    (s410Open_of_TH F hC hs ht hx3 hg1 hg5 hg6 hPhiA hsamp) htie

end Minimality.T24.TailS410
