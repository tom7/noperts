/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailHinge
public import Minimality.Type24TailS0S60

@[expose] public section

/-!
# Type 24 tail certificate for Support 319 (`T278 a1 ha0`, choice `10`)

Implements the single-triple certificate for **Support 319** (`046235|04v6x62v3-|+n2x-n3`),
closing note choice `10` (`TailCert x 1 0`) on `T` modulo `S319Open` (`CUT C` = `d236(0) ≥ d236(4)`,
the 3 `SAMP` `ρ`-literals `r35v1, r50v1, r50v2`, and strict `(q0, s0)` witnesses) and the `dd ≥ 1`
tie fallback `htie`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.TailS319

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge

/-! ### 1. Cycle, `ρ`, `σ`, and alignment for Support 319 (`T278`) -/

/-- Cycle `0 → 4 → 6 → 2 → 3 → 5` for `046235|04v6x62v3-|+n2x-n3` (Support 319). -/
def c319 : ZMod 6 → Fin 7 := ![0, 4, 6, 2, 3, 5]

theorem c319_inj : Function.Injective c319 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

/-- Consecutive-triple cross products along `c319`. -/
def nu319 (Y : Fin 7 → Fin 3 → ℝ) (j : ZMod 6) : Fin 3 → ℝ :=
  cross3 (Y (c319 (j + 1)) - Y (c319 j)) (Y (c319 (j + 2)) - Y (c319 j))

/-- Symbolic `ρ` for `T278` (`046235|04v6x62v3-|+n2x-n3`, Support 319). -/
def rho319 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(cross3 (cross3 (Y 4 - Y 0) (Y 6 - Y 0)) (cross3 (Y 2 - Y 6) (Y 3 - Y 6)))

/-- Symbolic `σ` for `T278` (`046235|04v6x62v3-|+n2x-n3`, Support 319). -/
def sig319 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (nu319 Y 2) (-(nu319 Y 3))

private theorem rho319_eq (Y : Fin 7 → Fin 3 → ℝ) :
    rho319 Y =
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det • (Y 0 - Y 6) -
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det • (Y 4 - Y 6) := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [rho319, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]; ring)

private theorem zmod6_add1 :
    ((0 : ZMod 6) + 1 = 1) ∧ ((1 : ZMod 6) + 1 = 2) ∧ ((2 : ZMod 6) + 1 = 3) ∧
      ((3 : ZMod 6) + 1 = 4) ∧ ((4 : ZMod 6) + 1 = 5) ∧ ((5 : ZMod 6) + 1 = 0) := by decide

private theorem zmod6_add2 :
    ((0 : ZMod 6) + 2 = 2) ∧ ((1 : ZMod 6) + 2 = 3) ∧ ((2 : ZMod 6) + 2 = 4) ∧
      ((3 : ZMod 6) + 2 = 5) ∧ ((4 : ZMod 6) + 2 = 0) ∧ ((5 : ZMod 6) + 2 = 1) := by decide

private theorem zc6 (i : ZMod 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem c319_eval :
    (c319 0 = 0) ∧ (c319 1 = 4) ∧ (c319 2 = 6) ∧ (c319 3 = 2) ∧
      (c319 4 = 3) ∧ (c319 5 = 5) := by decide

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

private theorem sig319_eq (Y : Fin 7 → Fin 3 → ℝ) :
    sig319 Y = (-(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det) • (Y 3 - Y 2) := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [sig319, nu319, zmod6_add1, zmod6_add2, c319_eval, cross3, Matrix.det_fin_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring)

/-- Exact rank-one alignment for `T278 a1 ha0`:
`pivC (rho319 Y) (sig319 Y) + (d236(5) * d236(0)) * a1 - (d236(5) * d236(4)) * ha0 = 0`. -/
theorem align319_id (x : Fin 7 → ℝ³) (a b : Fin 3) :
    let Y := frameY x 1 0 2 6
    let d236_0 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
    let d236_4 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
    let d236_5 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
    pivC (rho319 Y) (sig319 Y) a b +
      (d236_5 * d236_0) * rowL1_note x 1 0 2 6 1 0 a b -
      (d236_5 * d236_4) * rowL1_note x 1 0 2 6 0 0 a b = 0 := by
  intro Y d236_0 d236_4 d236_5
  rw [rho319_eq Y, sig319_eq Y]
  simp only [pivC, rowL1_note, rowsL1_lex, symOuter, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem halign_319_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ∃ c1 c0 : ℝ, 0 < c1 ∧ 0 ≤ c0 ∧ ∀ a b : Fin 3,
      pivC (rho319 (frameY x 1 0 2 6)) (sig319 (frameY x 1 0 2 6)) a b +
        c1 * rowL1_note x 1 0 2 6 1 0 a b -
        c0 * rowL1_note x 1 0 2 6 0 0 a b = 0 := by
  let Y := frameY x 1 0 2 6
  refine ⟨(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det *
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det,
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det *
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det,
    mul_pos (det_236_eq (frameY x 1 0 2 6) 5 ▸ det_236_w_pos F 5 (by decide))
      (det_236_eq (frameY x 1 0 2 6) 0 ▸ det_236_w_pos F 0 (by decide)),
    (mul_pos (det_236_eq (frameY x 1 0 2 6) 5 ▸ det_236_w_pos F 5 (by decide))
      (det_236_eq (frameY x 1 0 2 6) 4 ▸ det_236_w_pos F 4 (by decide))).le,
    align319_id x⟩

private theorem pairG_pivC_pos_of_align2 {x : Fin 7 → ℝ³} (ρ σ : Fin 3 → ℝ)
    (R1 R0 : Fin 3 → Fin 3 → ℝ) (c1 c0 : ℝ) (hc1 : 0 < c1) (hc0 : 0 ≤ c0)
    (hid : ∀ a b : Fin 3, pivC ρ σ a b + c1 * R1 a b - c0 * R0 a b = 0)
    (h1 : pairG (frameGram x 1 0 2 6) R1 < 0)
    (h0 : 0 ≤ pairG (frameGram x 1 0 2 6) R0) :
    0 < pairG (frameGram x 1 0 2 6) (pivC ρ σ) := by
  have hsum : pairG (frameGram x 1 0 2 6) (pivC ρ σ) +
      c1 * pairG (frameGram x 1 0 2 6) R1 - c0 * pairG (frameGram x 1 0 2 6) R0 = 0 := by
    simp only [pairG, Fin.sum_univ_three]
    have e00 := hid 0 0; have e01 := hid 0 1; have e02 := hid 0 2
    have e10 := hid 1 0; have e11 := hid 1 1; have e12 := hid 1 2
    have e20 := hid 2 0; have e21 := hid 2 1; have e22 := hid 2 2
    linear_combination frameGram x 1 0 2 6 0 0 * e00 + frameGram x 1 0 2 6 0 1 * e01 +
      frameGram x 1 0 2 6 0 2 * e02 + frameGram x 1 0 2 6 1 0 * e10 +
      frameGram x 1 0 2 6 1 1 * e11 + frameGram x 1 0 2 6 1 2 * e12 +
      frameGram x 1 0 2 6 2 0 * e20 + frameGram x 1 0 2 6 2 1 * e21 +
      frameGram x 1 0 2 6 2 2 * e22
  nlinarith

/-- **Support 319 (`T278 a1 ha0`):** proves `TailCert x 1 0` (note choice `10`) from `PivValid`
for `T278`, alignment `pivC (rho319 Y) (sig319 Y) + c1 * a1 - c0 * ha0 = 0` (`c1 > 0, c0 ≥ 0`),
and the `dd ≥ 1` tie fallback `pairG G (a1, 0) = 0 → IsRupert (univ.image x)`. -/
theorem tailCert_10 {x : Fin 7 → ℝ³} (hinj : Function.Injective x)
    (q0 s0 : Fin 3 → ℝ)
    (hpiv : PivValid (frameY x 1 0 2 6) c319 (rho319 (frameY x 1 0 2 6))
      (sig319 (frameY x 1 0 2 6)) q0 s0)
    (halign : ∃ c1 c0 : ℝ, 0 < c1 ∧ 0 ≤ c0 ∧ ∀ a b : Fin 3,
      pivC (rho319 (frameY x 1 0 2 6)) (sig319 (frameY x 1 0 2 6)) a b +
        c1 * rowL1_note x 1 0 2 6 1 0 a b -
        c0 * rowL1_note x 1 0 2 6 0 0 a b = 0)
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 1 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 1 0 := by
  intro hE _ hhold1 _ hfail1 _
  have hle : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 1 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL hfail1
  rcases lt_or_eq_of_le hle with hlt | heq
  · have ha0 : 0 ≤ pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) :=
      level0_nonneg_of_lexPosL (hhold1 0 (by decide))
    obtain ⟨c1, c0, hc1, hc0, hid⟩ := halign
    have hpivG := pairG_pivC_pos_of_align2 (rho319 (frameY x 1 0 2 6)) (sig319 (frameY x 1 0 2 6))
      (rowL1_note x 1 0 2 6 1 0) (rowL1_note x 1 0 2 6 0 0) c1 c0 hc1 hc0 hid hlt ha0
    exact pivLeaf_poly x 1 0 2 6 hE hinj (k := 6) (by norm_num) c319 c319_inj
      (rho319 (frameY x 1 0 2 6)) (sig319 (frameY x 1 0 2 6)) q0 s0
      hpiv.1 hpiv.2.1 hpiv.2.2.1 hpiv.2.2.2 hpivG
  · exact htie heq

/-! ### 2. Open `PivValid` literals and `pivValid_319_of_T` -/

/-- Remaining open `PivValid` literals for `T278` (`S319`: `046235|04v6x62v3-|+n2x-n3`) on `T`:
- `CUT C`: `0 ≤ d236(0) - d236(4)` (discharges all 8 `CUT C` literals `r04v1, r04v2, r04v3, r04v5,
  r35v0, r35v4, r50v3, r50v4`),
- the 3 `SAMP` `ρ`-literals `r35v1, r50v1, r50v2`,
- strict witness `(q0, s0)` obligations. -/
def S319Open (Y : Fin 7 → Fin 3 → ℝ) (q0 s0 : Fin 3 → ℝ) : Prop :=
  0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det ∧
  0 ≤ (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rho319 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, rho319 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, rho319 Y]).det ∧
  (∀ i : ZMod 6, ∀ w : Fin 7, w ≠ c319 i → w ≠ c319 (i + 1) →
    0 < (Matrix.of ![Y (c319 (i + 1)) - Y (c319 i), Y w - Y (c319 i), q0]).det) ∧
  (∀ i : ZMod 6, 0 < RimCell.omega s0 (Y (c319 (i + 1)) - Y (c319 i))
    (Y (c319 (i + 2)) - Y (c319 i)))

private theorem zc6' (_i : ZMod 6) : True := trivial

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

theorem pivValid_319_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (_ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (q0 s0 : Fin 3 → ℝ) (hopen : S319Open (frameY x 1 0 2 6) q0 s0) :
    PivValid (frameY x 1 0 2 6) c319 (rho319 (frameY x 1 0 2 6))
      (sig319 (frameY x 1 0 2 6)) q0 s0 := by
  let Y := frameY x 1 0 2 6
  obtain ⟨hcutC, hr35v1, hr50v1, hr50v2, hq0, hs0⟩ := hopen
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    linarith
  have hst1 := s_add_t_gt_one F hx3
  have hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det :=
    det_236_eq Y 0 ▸ det_236_w_pos F 0 (by decide)
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det :=
    det_236_eq Y 4 ▸ det_236_w_pos F 4 (by decide)
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
    det_236_eq Y 5 ▸ det_236_w_pos F 5 (by decide)
  have hd046_1 := d046_neg F 1 (by decide)
  have hd046_2 := d046_neg F 2 (by decide)
  have hd046_3 := d046_neg F 3 (by decide)
  have hd046_5 := d046_neg F 5 (by decide)
  have hd235_0 := d235_pos_of_r418 F 0 (Or.inl rfl)
  have hd235_6 := d235_pos_of_r418 F 6 (Or.inr (Or.inr (Or.inr rfl)))
  have hd0345_2 := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hst1 := s_add_t_gt_one F hx3
  have hg1' := g1_det_nonneg F hg1
  have hom_smul : ∀ (u v w : Fin 3 → ℝ) (k : ℝ),
      RimCell.omega (k • w) u v = k * (Matrix.of ![u, v, w]).det := fun u v w k => by
    simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring
  have hdet_rho : ∀ (a b : Fin 3 → ℝ),
      (Matrix.of ![a, b, rho319 Y]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det * (Matrix.of ![a, b, Y 0 - Y 6]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det * (Matrix.of ![a, b, Y 4 - Y 6]).det := by
    intro a b
    rw [rho319_eq Y]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hr04 : ∀ w : Fin 7, (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y w - Y 0]).det ≤ 0 →
      0 ≤ (Matrix.of ![Y 4 - Y 0, Y w - Y 0, rho319 Y]).det := fun w hw => by
    rw [hdet_rho]
    have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
        (Matrix.of ![Y 4 - Y 0, Y w - Y 0, Y 0 - Y 6]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
        (Matrix.of ![Y 4 - Y 0, Y w - Y 0, Y 4 - Y 6]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y w - Y 0]).det) *
        ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
         (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hcutC
  have hr46 : ∀ w : Fin 7, (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y w - Y 0]).det ≤ 0 →
      0 ≤ (Matrix.of ![Y 6 - Y 4, Y w - Y 4, rho319 Y]).det := fun w hw => by
    rw [hdet_rho]
    have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
        (Matrix.of ![Y 6 - Y 4, Y w - Y 4, Y 0 - Y 6]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
        (Matrix.of ![Y 6 - Y 4, Y w - Y 4, Y 4 - Y 6]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y w - Y 0]).det) *
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
  have hr62 : ∀ w : Fin 7, 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det →
      0 ≤ (Matrix.of ![Y 2 - Y 6, Y w - Y 6, rho319 Y]).det := fun w hw => by
    rw [hdet_rho]
    have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
        (Matrix.of ![Y 2 - Y 6, Y w - Y 6, Y 0 - Y 6]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
        (Matrix.of ![Y 2 - Y 6, Y w - Y 6, Y 4 - Y 6]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hw
  have hr23 : ∀ w : Fin 7, 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det →
      0 ≤ (Matrix.of ![Y 3 - Y 2, Y w - Y 2, rho319 Y]).det := fun w hw => by
    rw [hdet_rho]
    have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
        (Matrix.of ![Y 3 - Y 2, Y w - Y 2, Y 0 - Y 6]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
        (Matrix.of ![Y 3 - Y 2, Y w - Y 2, Y 4 - Y 6]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg hg1' hw
  refine ⟨?_, hq0, ?_, hs0⟩
  · intro i w hw0 hw1
    rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod6_add1, c319_eval] at hw0 hw1 ⊢ <;>
      rcases zw7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw0
    · exact hr04 1 hd046_1.le
    · exact hr04 2 hd046_2.le
    · exact hr04 3 hd046_3.le
    · exact absurd rfl hw1
    · exact hr04 5 hd046_5.le
    · exact hr04 6 (by simp [Matrix.det_fin_three]; ring_nf; exact le_rfl)
    · exact hr46 0 (by simp [Matrix.det_fin_three])
    · exact hr46 1 hd046_1.le
    · exact hr46 2 hd046_2.le
    · exact hr46 3 hd046_3.le
    · exact absurd rfl hw0
    · exact hr46 5 hd046_5.le
    · exact absurd rfl hw1
    · exact hr62 0 hd236_0.le
    · exact hr62 1 (det_236_eq Y 1 ▸ (det_236_w_pos F 1 (by decide)).le)
    · exact absurd rfl hw1
    · exact hr62 3 (by simp [Matrix.det_fin_three]; ring_nf; exact le_rfl)
    · exact hr62 4 hd236_4.le
    · exact hr62 5 hd236_5.le
    · exact absurd rfl hw0
    · exact hr23 0 hd236_0.le
    · exact hr23 1 (det_236_eq Y 1 ▸ (det_236_w_pos F 1 (by decide)).le)
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact hr23 4 hd236_4.le
    · exact hr23 5 hd236_5.le
    · exact hr23 6 (by simp [Matrix.det_fin_three]; ring_nf; exact le_rfl)
    · -- i=4 (3 -> 5): w=0..6
      rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 4 - Y 6]).det =
          s * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
          ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
           (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
      rw [hid]; exact mul_nonneg (mul_nonneg hs.le (by linarith)) hcutC
    · exact hr35v1
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg hg1' hd236_5.le
    · exact absurd rfl hw0
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 4 - Y 6]).det =
          (s + t - 1) * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
          ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
           (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
      rw [hid]; exact mul_nonneg (mul_nonneg hst1.le (by linarith)) hcutC
    · exact absurd rfl hw1
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_5.le
    · -- i=5 (5 -> 0): w=0..6
      exact absurd rfl hw1
    · exact hr50v1
    · exact hr50v2
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 4 - Y 6]).det =
          s * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
          ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
           (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
      rw [hid]; exact mul_nonneg (mul_nonneg hs.le (by linarith)) hcutC
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
          ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
           (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hcutC
    · exact absurd rfl hw0
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_0.le
  · intro i
    rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod6_add1, zmod6_add2, c319_eval]
    · -- i=0: g0(046), T from hg1
      rw [sig319_eq Y, hom_smul]
      have h0 : -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det *
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by ring
      rw [h0]
      exact mul_nonneg hg1' hd236_5.le
    · -- i=1: g1(462), S0X: (-d236 5) * (-d236 4) > 0
      rw [sig319_eq Y, hom_smul]
      have h0 : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]; nlinarith
    · -- i=2: g2(623), IDZERO
      rw [sig319_eq Y, hom_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 3 - Y 2]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0, mul_zero]
    · -- i=3: g3(235), IDZERO
      rw [sig319_eq Y, hom_smul]
      have h0 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 3 - Y 2]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0, mul_zero]
    · -- i=4: g4(350), S0X
      rw [sig319_eq Y, hom_smul]
      have h0 : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 3 - Y 2]).det =
          (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]; nlinarith
    · -- i=5: g5(504), S0xFac + hx3
      rw [sig319_eq Y, hom_smul]
      have h0 : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
      rw [h0]; nlinarith

/-- **Corollary `tailCert_10_of_TH`:** discharges `TailCert x 1 0` (note choice `10`) on `T ∧ H`
modulo `S319Open` and the `dd ≥ 1` tie fallback `htie`. -/
theorem tailCert_10_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (q0 s0 : Fin 3 → ℝ) (hopen : S319Open (frameY x 1 0 2 6) q0 s0)
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 1 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 1 0 :=
  tailCert_10 (EdgeViewLink.inj_of_fac24 F) q0 s0
    (pivValid_319_of_T F hs ht hx3 hg1 q0 s0 hopen)
    (halign_319_of_T F) htie

/-- `CUT C`: `0 < d236(0) - d236(4)` on `T ∧ H`, proved from the exact identity
`Y 3 1 * (d236(0) - d236(4)) = Y 4 1 * d236(0) + t * PhiB Y`. -/
theorem s319_cutC_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    0 < (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
          frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
          frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2]).det -
        (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
          frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
          frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2]).det := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) :=
    frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := fun k => by
    have hk := congrFun hy3 k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  have hb3 : 0 < Y 3 1 := coord_pos_1 F 3 (Or.inl rfl)
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det :=
    det_236_eq Y 0 ▸ det_236_w_pos F 0 (by decide)
  have hid : Y 3 1 * ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) =
      Y 4 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det + t * PhiB Y := by
    dsimp only [PhiB]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2, Y6, h3c]; ring
  have hrhs : 0 < Y 4 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det + t * PhiB Y :=
    add_pos_of_pos_of_nonneg (mul_pos hb4 hd236_0) (mul_nonneg ht.le hPhiB)
  rw [← hid] at hrhs
  exact (mul_pos_iff_of_pos_left hb3).mp hrhs

def qPairs6 : Finset (ZMod 6 × Fin 7) :=
  Finset.filter (fun p : ZMod 6 × Fin 7 => p.2 ≠ c319 p.1 ∧ p.2 ≠ c319 (p.1 + 1)) Finset.univ

theorem qPairs6_ne : qPairs6.Nonempty := ⟨(0, 1), by decide⟩

def qPairs6' : Finset (ZMod 6 × Fin 7) :=
  qPairs6.filter (fun p => ¬(p.1 = 0 ∧ p.2 = 6 ∨ p.1 = 1 ∧ p.2 = 0))

theorem qPairs6'_ne : qPairs6'.Nonempty := ⟨(2, 3), by decide⟩

open Minimality.T24.TailS0S60
open Classical

/-- Explicit strict perturbation witness `q0` for Support 319 (`T278`). -/
noncomputable def q0_319_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  if (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det = 0 then
    strictPerturb qPairs6 qPairs6_ne
      (fun p v => (Matrix.of ![Y (c319 (p.1 + 1)) - Y (c319 p.1), Y p.2 - Y (c319 p.1), v]).det)
      (strictPerturb qPairs6' qPairs6'_ne
        (fun p v => (Matrix.of ![Y (c319 (p.1 + 1)) - Y (c319 p.1), Y p.2 - Y (c319 p.1), v]).det)
        (rho319 Y) (Y 0 - Y 6))
      (Y 0 - Y 2)
  else
    strictPerturb qPairs6 qPairs6_ne
      (fun p v => (Matrix.of ![Y (c319 (p.1 + 1)) - Y (c319 p.1), Y p.2 - Y (c319 p.1), v]).det)
      (rho319 Y) (Y 0 - Y 2)

/-- Explicit strict perturbation witness `s0` for Support 319 (`T278`). -/
noncomputable def s0_319_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  strictPerturb Finset.univ ⟨0, Finset.mem_univ _⟩
    (fun j v => RimCell.omega v (Y (c319 (j + 1)) - Y (c319 j)) (Y (c319 (j + 2)) - Y (c319 j)))
    (sig319 Y) (q0_319_TH Y)

/-- The 3 `rho319` literals on `T ∧ H` that do not follow purely from `T ∧ H` (`r35v1, r50v1, r50v2`),
though they hold strictly on all 40,781 sampled `T ∧ H` shapes. -/
def S319Samp (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  0 < (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rho319 Y]).det ∧
  0 < (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, rho319 Y]).det ∧
  0 < (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, rho319 Y]).det

private theorem rho319_id_350 (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ)
    (h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k)) :
    (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, rho319 Y]).det =
      s * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
      ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
       (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
  rw [rho319_eq Y]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [h3c 0, h3c 1, h3c 2]; ring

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

private theorem rho319_id_352 (Y : Fin 7 → Fin 3 → ℝ) :
    (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, rho319 Y]).det =
      (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
  rw [rho319_eq Y]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem rho319_id_354 (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ)
    (h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k)) :
    (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, rho319 Y]).det =
      (s + t - 1) * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
      ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
       (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
  have h1 : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 0 - Y 6]).det =
      (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; rw [h3c 0, h3c 1, h3c 2]; ring
  have h2 : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 4 - Y 6]).det =
      (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; rw [h3c 0, h3c 1, h3c 2]; ring
  have hdet : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, rho319 Y]).det =
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
        (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 0 - Y 6]).det -
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
        (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 4 - Y 6]).det := by
    rw [rho319_eq Y]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdet, h1, h2]; ring

private theorem rho319_id_356 (Y : Fin 7 → Fin 3 → ℝ) :
    (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, rho319 Y]).det =
      (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det) *
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
  rw [rho319_eq Y]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem s319_hr_pos_of_ne (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k))
    (hcutC : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det)
    (hd046_1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det < 0)
    (hd046_2 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det < 0)
    (hd046_3 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det < 0)
    (hd046_5 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det < 0)
    (hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det)
    (hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det)
    (hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det)
    (hst1 : 0 < s + t - 1)
    (hsamp : S319Samp Y) :
    ∀ (j : ZMod 6) (u : Fin 7), u ≠ c319 j → u ≠ c319 (j + 1) →
      ¬(j = 0 ∧ u = 6 ∨ j = 1 ∧ u = 0 ∨ j = 2 ∧ u = 3 ∨
        j = 3 ∧ (u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5 ∨ u = 6) ∨ j = 4 ∧ u = 2) →
      0 < (Matrix.of ![Y (c319 (j + 1)) - Y (c319 j), Y u - Y (c319 j), rho319 Y]).det := by
  have hdet_rho : ∀ (a b : Fin 3 → ℝ),
      (Matrix.of ![a, b, rho319 Y]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det * (Matrix.of ![a, b, Y 0 - Y 6]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det * (Matrix.of ![a, b, Y 4 - Y 6]).det := by
    intro a b; rw [rho319_eq Y]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  intro j u h1 h2 hnot
  focus
    rcases zc6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod6_add1, c319_eval] at h1 h2 ⊢ <;>
      rcases zw7 u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h1
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det) *
          ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
           (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hcutC
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
          ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
           (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hcutC
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det) *
          ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
           (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hcutC
    · exact absurd rfl h2
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
          ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
           (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hcutC
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hnot
    · exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) hnot
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hd236_4
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hd236_4
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hd236_4
    · exact absurd rfl h1
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hd236_4
    · exact absurd rfl h2
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 2 - Y 6, Y 0 - Y 6, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 2 - Y 6, Y 0 - Y 6, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hd236_0
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 2 - Y 6, Y 1 - Y 6, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 2 - Y 6, Y 1 - Y 6, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hd236_1
    · exact absurd rfl h2
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hnot
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 2 - Y 6, Y 4 - Y 6, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 2 - Y 6, Y 4 - Y 6, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hd236_4
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hd236_5
    · exact absurd rfl h1
    · exact absurd (by decide) hnot
    · exact absurd (by decide) hnot
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd (by decide) hnot
    · exact absurd (by decide) hnot
    · exact absurd (by decide) hnot
    · rw [rho319_id_350 Y s t h3c]; exact mul_pos (mul_pos hs (by linarith)) hcutC
    · exact hsamp.1
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hnot
    · exact absurd rfl h1
    · rw [rho319_id_354 Y s t h3c]; exact mul_pos (mul_pos hst1 (by linarith)) hcutC
    · exact absurd rfl h2
    · rw [rho319_id_356 Y]; exact mul_pos (by linarith) hd236_5
    · exact absurd rfl h2
    · exact hsamp.2.1
    · exact hsamp.2.2
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 4 - Y 6]).det =
          s * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
          ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
           (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
      rw [hid]; exact mul_pos (mul_pos hs (by linarith)) hcutC
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
          ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
           (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hcutC
    · exact absurd rfl h1
    · rw [hdet_rho]
      have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
          (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 4 - Y 6]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_pos (by linarith) hd236_0
private theorem s319_hr_nonneg (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k))
    (hcutC : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det)
    (hd046_1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det < 0)
    (hd046_2 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det < 0)
    (hd046_3 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det < 0)
    (hd046_5 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det < 0)
    (hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det)
    (hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det)
    (hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det)
    (hst1 : 0 < s + t - 1)
    (hg1' : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hsamp : S319Samp Y) :
    ∀ (j : ZMod 6) (u : Fin 7), u ≠ c319 j → u ≠ c319 (j + 1) →
      0 ≤ (Matrix.of ![Y (c319 (j + 1)) - Y (c319 j), Y u - Y (c319 j), rho319 Y]).det := by
  intro j u h1 h2
  by_cases hspec : j = 0 ∧ u = 6 ∨ j = 1 ∧ u = 0 ∨ j = 2 ∧ u = 3 ∨
      j = 3 ∧ (u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5 ∨ u = 6) ∨ j = 4 ∧ u = 2
  · have hdet_rho : ∀ (a b : Fin 3 → ℝ),
        (Matrix.of ![a, b, rho319 Y]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det * (Matrix.of ![a, b, Y 0 - Y 6]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det * (Matrix.of ![a, b, Y 4 - Y 6]).det := by
      intro a b; rw [rho319_eq Y]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu⟩ | ⟨rfl, rfl⟩ <;>
      simp only [zmod6_add1, c319_eval]
    · rw [hdet_rho]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
    · rw [hdet_rho]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
    · rw [hdet_rho]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
    · rcases hu with rfl | rfl | rfl | rfl | rfl
      · rw [hdet_rho]
        have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
            (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, Y 0 - Y 6]).det -
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
            (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, Y 4 - Y 6]).det =
            (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hid]; exact mul_nonneg hg1' hd236_0.le
      · rw [hdet_rho]
        have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
            (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, Y 0 - Y 6]).det -
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
            (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, Y 4 - Y 6]).det =
            (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hid]; exact mul_nonneg hg1' hd236_1.le
      · rw [hdet_rho]
        have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
            (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 6]).det -
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
            (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 4 - Y 6]).det =
            (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hid]; exact mul_nonneg hg1' hd236_4.le
      · rw [hdet_rho]
        have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
            (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det -
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
            (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 6]).det =
            (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hid]; exact mul_nonneg hg1' hd236_5.le
      · rw [hdet_rho]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
    · rw [rho319_id_352 Y]; exact mul_nonneg hg1' hd236_5.le
  · exact (s319_hr_pos_of_ne Y s t hs ht h3c hcutC hd046_1 hd046_2 hd046_3 hd046_5
      hd236_0 hd236_1 hd236_4 hd236_5 hst1 hsamp j u h1 h2 hspec).le

private theorem s319_hq0 (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ)
    (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y2 : Y 2 = ![0, 1, 0]) (Y6 : Y 6 = ![0, 0, 1])
    (hs : 0 < s) (ht : 0 < t)
    (h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k))
    (hcutC : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det)
    (ha3 : 0 < Y 3 0) (hc3 : 0 < Y 3 2)
    (hd046_1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det < 0)
    (hd046_2 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det < 0)
    (hd046_3 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det < 0)
    (hd046_5 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det < 0)
    (hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det)
    (hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det)
    (hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det)
    (hst1 : 0 < s + t - 1)
    (hg1' : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hsamp : S319Samp Y)
    (hg1t : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ∨ 1 < t) :
    ∀ i : ZMod 6, ∀ w : Fin 7, w ≠ c319 i → w ≠ c319 (i + 1) →
      0 < (Matrix.of ![Y (c319 (i + 1)) - Y (c319 i), Y w - Y (c319 i), q0_319_TH Y]).det := by
  have hdet_rho : ∀ (a b : Fin 3 → ℝ),
      (Matrix.of ![a, b, rho319 Y]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det * (Matrix.of ![a, b, Y 0 - Y 6]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det * (Matrix.of ![a, b, Y 4 - Y 6]).det := by
    intro a b; rw [rho319_eq Y]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hr_nonneg := s319_hr_nonneg Y s t hs ht h3c hcutC hd046_1 hd046_2 hd046_3 hd046_5
    hd236_0 hd236_1 hd236_4 hd236_5 hst1 hg1' hsamp
  have hr_pos_of_ne := s319_hr_pos_of_ne Y s t hs ht h3c hcutC hd046_1 hd046_2 hd046_3 hd046_5
    hd236_0 hd236_1 hd236_4 hd236_5 hst1 hsamp
  classical
  intro i w hw0 hw1
  have hmem : (i, w) ∈ qPairs6 := by
    simp only [qPairs6, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hw0, hw1⟩
  let f6 := fun (p : ZMod 6 × Fin 7) (v : Fin 3 → ℝ) =>
    (Matrix.of ![Y (c319 (p.1 + 1)) - Y (c319 p.1), Y p.2 - Y (c319 p.1), v]).det
  have hlin6 : ∀ p w1 w2 c, f6 p (w1 + c • w2) = f6 p w1 + c * f6 p w2 :=
    fun p w1 w2 c => det_edge_lin Y c319 p.1 p.2 w1 w2 c
  have hu1_pos_06 : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 0 - Y 2]).det := by
    have hid : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 0 - Y 2]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; linarith
  by_cases hg1z : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det = 0
  ·
      have ht1 : 1 < t := by
        rcases hg1t with hpos | ht1
        · exfalso; linarith
        · exact ht1
      dsimp only [q0_319_TH]; rw [ite_eq_left hg1z]
      let u1 := strictPerturb qPairs6' qPairs6'_ne f6 (rho319 Y) (Y 0 - Y 6)
      have hu1_pos' : ∀ p ∈ qPairs6', 0 < f6 p u1 := by
        refine strictPerturb_pos qPairs6' qPairs6'_ne f6 hlin6 (rho319 Y) (Y 0 - Y 6)
          (fun p hp => by
            simp only [qPairs6', qPairs6, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact hr_nonneg p.1 p.2 hp.1.1 hp.1.2)
          (fun p hp hz => by
            simp only [qPairs6', qPairs6, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rcases p with ⟨j, u⟩
            by_cases hspec : j = 0 ∧ u = 6 ∨ j = 1 ∧ u = 0 ∨ j = 2 ∧ u = 3 ∨
                j = 3 ∧ (u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5 ∨ u = 6) ∨ j = 4 ∧ u = 2
            · rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu⟩ | ⟨rfl, rfl⟩
              · exact absurd (Or.inl ⟨rfl, rfl⟩) hp.2
              · exact absurd (Or.inr ⟨rfl, rfl⟩) hp.2
              · dsimp only [f6]; simp only [zmod6_add1, c319_eval]
                have hid : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 0 - Y 6]).det =
                    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
                  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
                rw [hid]; exact hd236_0
              · rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                  dsimp only [f6] <;> simp only [zmod6_add1, c319_eval]
                · have hid : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, Y 0 - Y 6]).det =
                      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
                    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
                  rw [hid]; exact hd236_0
                · have hid : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, Y 0 - Y 6]).det = Y 3 0 + Y 3 2 := by
                    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2, Y6]; ring
                  rw [hid]; exact add_pos ha3 hc3
                · have hid : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 6]).det =
                      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
                      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
                    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
                  rw [hid, hg1z, sub_zero]; exact hd236_0
                · have hid : t * (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det =
                      (t - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det +
                      s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
                    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
                  have hrhs : 0 < t * (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det := by
                    rw [hid, hg1z, mul_zero, add_zero]
                    exact mul_pos (sub_pos.mpr ht1) hd236_0
                  exact (mul_pos_iff_of_pos_left ht).mp hrhs
                · have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 6]).det =
                      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
                    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
                  rw [hid]; exact hd236_0
              · dsimp only [f6]; simp only [zmod6_add1, c319_eval]
                have hid : t * (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, Y 0 - Y 6]).det =
                    (t - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det +
                    s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
                  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; rw [h3c 0, h3c 1, h3c 2]; ring
                have hrhs : 0 < t * (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, Y 0 - Y 6]).det := by
                  rw [hid, hg1z, mul_zero, add_zero]
                  exact mul_pos (sub_pos.mpr ht1) hd236_0
                exact (mul_pos_iff_of_pos_left ht).mp hrhs
            · exact absurd hz (ne_of_gt (hr_pos_of_ne j u hp.1.1 hp.1.2 hspec)))
      refine strictPerturb_pos qPairs6 qPairs6_ne f6 hlin6 u1 (Y 0 - Y 2)
        (fun p hp => by
          by_cases h0 : p.1 = 0 ∧ p.2 = 6 ∨ p.1 = 1 ∧ p.2 = 0
          · rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hpe : p = (0, 6) := Prod.ext h1 h2
              rw [hpe]
              have hfu : f6 (0, 6) (Y 0 - Y 6) = 0 := by
                simp only [f6, zmod6_add1, c319_eval, Matrix.det_fin_three, Matrix.of_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
              have hfr : f6 (0, 6) (rho319 Y) = 0 := by
                dsimp only [f6]; simp only [zmod6_add1, c319_eval]; rw [hdet_rho]
                simp only [Matrix.det_fin_three, Matrix.of_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
              dsimp only [u1, strictPerturb]; rw [hlin6, hfr, hfu, mul_zero, add_zero]
            · have hpe : p = (1, 0) := Prod.ext h1 h2
              rw [hpe]
              have hfu : f6 (1, 0) (Y 0 - Y 6) = 0 := by
                simp only [f6, zmod6_add1, c319_eval, Matrix.det_fin_three, Matrix.of_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
              have hfr : f6 (1, 0) (rho319 Y) = 0 := by
                dsimp only [f6]; simp only [zmod6_add1, c319_eval]; rw [hdet_rho]
                simp only [Matrix.det_fin_three, Matrix.of_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
              dsimp only [u1, strictPerturb]; rw [hlin6, hfr, hfu, mul_zero, add_zero]
          · exact (hu1_pos' p (Finset.mem_filter.mpr ⟨hp, h0⟩)).le)
        (fun p hp hz => by
          by_cases h0 : p.1 = 0 ∧ p.2 = 6 ∨ p.1 = 1 ∧ p.2 = 0
          · rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hpe : p = (0, 6) := Prod.ext h1 h2
              rw [hpe]; dsimp only [f6]; simp only [zmod6_add1, c319_eval]; exact hu1_pos_06
            · have hpe : p = (1, 0) := Prod.ext h1 h2
              rw [hpe]; dsimp only [f6]; simp only [zmod6_add1, c319_eval]
              have hid : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 0 - Y 2]).det =
                  (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 0 - Y 2]).det := by
                simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
              rw [hid]; exact hu1_pos_06
          · exact absurd hz (ne_of_gt (hu1_pos' p (Finset.mem_filter.mpr ⟨hp, h0⟩))))
        (i, w) hmem
  ·
      dsimp only [q0_319_TH]; rw [ite_eq_right hg1z]
      refine strictPerturb_pos qPairs6 qPairs6_ne f6 hlin6 (rho319 Y) (Y 0 - Y 2)
        (fun p hp => by
          simp only [qPairs6, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hr_nonneg p.1 p.2 hp.1 hp.2)
        (fun p hp hz => by
          simp only [qPairs6, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases p with ⟨j, u⟩
          by_cases hspec : j = 0 ∧ u = 6 ∨ j = 1 ∧ u = 0 ∨ j = 2 ∧ u = 3 ∨
              j = 3 ∧ (u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5 ∨ u = 6) ∨ j = 4 ∧ u = 2
          · rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu⟩ | ⟨rfl, rfl⟩
            · dsimp only [f6]; simp only [zmod6_add1, c319_eval]; exact hu1_pos_06
            · dsimp only [f6]; simp only [zmod6_add1, c319_eval]
              have hid : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 0 - Y 2]).det =
                  (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 0 - Y 2]).det := by
                simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
              rw [hid]; exact hu1_pos_06
            · dsimp only [f6]; simp only [zmod6_add1, c319_eval]
              have hid : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 0 - Y 2]).det =
                  (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
                simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
              rw [hid]; exact hd236_0
            · rcases hu with rfl | rfl | rfl | rfl | rfl
              · exfalso; apply ne_of_gt _ hz
                dsimp only [f6]; simp only [zmod6_add1, c319_eval]; rw [hdet_rho]
                have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
                    (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, Y 0 - Y 6]).det -
                    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
                    (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, Y 4 - Y 6]).det =
                    (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
                    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
                  simp only [Matrix.det_fin_three, Matrix.of_apply,
                    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
                rw [hid]; exact mul_pos (lt_of_le_of_ne hg1' (fun heq => hg1z (by linarith))) hd236_0
              · exfalso; apply ne_of_gt _ hz
                dsimp only [f6]; simp only [zmod6_add1, c319_eval]; rw [hdet_rho]
                have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
                    (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, Y 0 - Y 6]).det -
                    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
                    (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, Y 4 - Y 6]).det =
                    (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
                    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
                  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
                rw [hid]; exact mul_pos (lt_of_le_of_ne hg1' (fun heq => hg1z (by linarith))) hd236_1
              · exfalso; apply ne_of_gt _ hz
                dsimp only [f6]; simp only [zmod6_add1, c319_eval]; rw [hdet_rho]
                have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
                    (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 6]).det -
                    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
                    (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 4 - Y 6]).det =
                    (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
                    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
                  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
                rw [hid]; exact mul_pos (lt_of_le_of_ne hg1' (fun heq => hg1z (by linarith))) hd236_4
              · exfalso; apply ne_of_gt _ hz
                dsimp only [f6]; simp only [zmod6_add1, c319_eval]; rw [hdet_rho]
                have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det *
                    (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det -
                    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
                    (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 6]).det =
                    (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
                    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
                  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
                rw [hid]; exact mul_pos (lt_of_le_of_ne hg1' (fun heq => hg1z (by linarith))) hd236_5
              · dsimp only [f6]; simp only [zmod6_add1, c319_eval]; exact hd236_0
            · exfalso; apply ne_of_gt _ hz
              dsimp only [f6]; simp only [zmod6_add1, c319_eval]
              rw [rho319_id_352 Y]
              exact mul_pos (lt_of_le_of_ne hg1' (fun heq => hg1z (by linarith))) hd236_5
          · exact absurd hz (ne_of_gt (hr_pos_of_ne j u hp.1 hp.2 hspec)))
        (i, w) hmem
private theorem s319_hs0 (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ)
    (h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k))
    (hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det)
    (hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det)
    (hd0345_2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det)
    (hd235_0 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det < 0)
    (hg1' : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hq0 : ∀ i : ZMod 6, ∀ w : Fin 7, w ≠ c319 i → w ≠ c319 (i + 1) →
      0 < (Matrix.of ![Y (c319 (i + 1)) - Y (c319 i), Y w - Y (c319 i), q0_319_TH Y]).det) :
    ∀ i : ZMod 6, 0 < RimCell.omega (s0_319_TH Y) (Y (c319 (i + 1)) - Y (c319 i))
      (Y (c319 (i + 2)) - Y (c319 i)) := by
  have hom_smul : ∀ (u v w : Fin 3 → ℝ) (k : ℝ),
      RimCell.omega (k • w) u v = k * (Matrix.of ![u, v, w]).det := fun u v w k => by
    simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring
  intro i
  refine strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
    (fun j v => RimCell.omega v (Y (c319 (j + 1)) - Y (c319 j)) (Y (c319 (j + 2)) - Y (c319 j)))
    (fun j w1 w2 c => omega_edge_lin Y c319 j w1 w2 c)
    (sig319 Y) (q0_319_TH Y)
    (fun j _ => by
      rcases zc6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [zmod6_add1, zmod6_add2, c319_eval]
      · rw [sig319_eq Y, hom_smul]
        have hgoal : -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det *
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
            (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by ring
        rw [hgoal]; exact mul_nonneg hg1' hd236_5.le
      · rw [sig319_eq Y, hom_smul]
        have hgoal : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 3 - Y 2]).det =
            -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hgoal]; nlinarith
      · rw [sig319_eq Y, hom_smul]
        have hgoal : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 3 - Y 2]).det = 0 := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hgoal, mul_zero]
      · rw [sig319_eq Y, hom_smul]
        have hgoal : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 3 - Y 2]).det = 0 := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hgoal, mul_zero]
      · rw [sig319_eq Y, hom_smul]
        have hgoal : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 3 - Y 2]).det =
            (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hgoal]; nlinarith
      · rw [sig319_eq Y, hom_smul]
        have hgoal : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 3 - Y 2]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; rw [h3c 0, h3c 1, h3c 2]; ring
        rw [hgoal]; nlinarith)
    (fun j _ hz => by
      rcases zc6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [zmod6_add1, zmod6_add2, c319_eval] at hz ⊢
      · exact hq0 0 6 (by decide) (by decide)
      · exfalso; apply ne_of_gt _ hz
        rw [sig319_eq Y, hom_smul]
        have hgoal : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 3 - Y 2]).det =
            -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hgoal]; nlinarith
      · exact hq0 2 3 (by decide) (by decide)
      · exact hq0 3 5 (by decide) (by decide)
      · exfalso; apply ne_of_gt _ hz
        rw [sig319_eq Y, hom_smul]
        have hgoal : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 3 - Y 2]).det =
            (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hgoal]; nlinarith
      · exfalso; apply ne_of_gt _ hz
        rw [sig319_eq Y, hom_smul]
        have hgoal : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 3 - Y 2]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; rw [h3c 0, h3c 1, h3c 2]; ring
        rw [hgoal]; nlinarith)
    i (Finset.mem_univ _)

/-- Discharges `S319Open` on `T ∧ H` modulo `S319Samp` and `0 < g1 ∨ 1 < t`
(when `g1 = 0 ∧ t = 1`, `q0` cannot exist because `i=0,w=6` and `i=3,w=5` are antiparallel). -/
theorem s319Open_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (_hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hsamp : S319Samp (frameY x 1 0 2 6))
    (hg1t : 0 < -(Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det ∨ 1 < t) :
    S319Open (frameY x 1 0 2 6) (q0_319_TH (frameY x 1 0 2 6)) (s0_319_TH (frameY x 1 0 2 6)) := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := fun k => by
    have hk := congrFun hy3 k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  have hcutC := s319_cutC_of_TH F ht hx3 hPhiB
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hc3 : 0 < Y 3 2 := coord_pos_0 F 3 (Or.inl rfl)
  have hd046_1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det < 0 := d046_neg F 1 (Or.inl rfl)
  have hd046_2 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det < 0 := d046_neg F 2 (Or.inr (Or.inl rfl))
  have hd046_3 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det < 0 := d046_neg F 3 (Or.inr (Or.inr (Or.inl rfl)))
  have hd046_5 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det < 0 := d046_neg F 5 (Or.inr (Or.inr (Or.inr rfl)))
  have hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := det_236_eq Y 0 ▸ det_236_w_pos F 0 (by decide)
  have hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := det_236_eq Y 1 ▸ det_236_w_pos F 1 (by decide)
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := det_236_eq Y 4 ▸ det_236_w_pos F 4 (by decide)
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := det_236_eq Y 5 ▸ det_236_w_pos F 5 (by decide)
  have hd0345_2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hd235_0 := d235_pos_of_r418 F 0 (Or.inl rfl)
  have hst1 := s_add_t_gt_one F hx3
  have hg1' := g1_det_nonneg F hg1
  have hq0 := s319_hq0 Y s t Y0 Y1 Y2 Y6 hs ht h3c hcutC ha3 hc3 hd046_1 hd046_2 hd046_3 hd046_5
    hd236_0 hd236_1 hd236_4 hd236_5 hst1 hg1' hsamp hg1t
  exact ⟨hcutC.le, hsamp.1.le, hsamp.2.1.le, hsamp.2.2.le, hq0,
    s319_hs0 Y s t h3c hd236_4 hd236_5 hd0345_2 (by linarith) hg1' hq0⟩

/-- Discharges `TailCert x 1 0` on `T ∧ H` modulo `S319Samp`, `0 < g1 ∨ 1 < t`, and `htie`. -/
theorem tailCert_10_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hsamp : S319Samp (frameY x 1 0 2 6))
    (hg1t : 0 < -(Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det ∨ 1 < t)
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 1 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 1 0 :=
  tailCert_10_of_TH F hC hs ht hx3 hg1
    (q0_319_TH (frameY x 1 0 2 6)) (s0_319_TH (frameY x 1 0 2 6))
    (s319Open_of_TH F hC hs ht hx3 hg1 hPhiB hsamp hg1t) htie

end Minimality.T24.TailS319
