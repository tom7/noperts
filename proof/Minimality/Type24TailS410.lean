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

end Minimality.T24.TailS410
