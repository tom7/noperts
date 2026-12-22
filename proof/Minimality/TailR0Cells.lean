/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.RimCellClosed
public import Minimality.TailLam2Split
public import Minimality.TailClassALits
public import Minimality.TailK1cTies
public import Minimality.TailR0Wedge
public import Minimality.Q4Conic

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Minimality.TailR0Cells

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.Q4Conic
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailR0Wedge Minimality.T24.Corner

/-! ### 1. Shared frame & injectivity helpers -/

theorem inj_of_fac24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have hsep : ∀ a b : Fin 7, a ≠ b →
      ∃ t : Fin 9, (a ∈ s0x_S24 t ∧ b ∉ s0x_S24 t) ∨ (b ∈ s0x_S24 t ∧ a ∉ s0x_S24 t) := by
    decide
  obtain ⟨t, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := hsep i j hne
  · have := F.zero t i ha; have := F.neg t j hb; rw [hij] at *; linarith
  · have := F.zero t j hb; have := F.neg t i ha; rw [hij] at *; linarith

theorem emb_frameE_eq {x : Fin 7 → ℝ³} (v : Fin 3 → ℝ) :
    emb (frameE x 1 0 2 6) v =
      v 0 • (x 0 - x 1) + v 1 • (x 2 - x 1) + v 2 • (x 6 - x 1) := by
  ext i
  simp [emb_apply, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem inner_emb_frameE {x : Fin 7 → ℝ³} {s t : ℝ} (_H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (v : Fin 3 → ℝ) (i : Fin 7) :
    ⟪x i - x 1, emb (frameE x 1 0 2 6) v⟫ = ((Gm x) *ᵥ v) ⬝ᵥ Yf x i := by
  have hi : x i - x 1 = emb (frameE x 1 0 2 6) (Yf x i) := by
    rw [sub_eq_iff_eq_add']
    exact frame_eq x 1 0 2 6 hE i
  rw [hi, inner_emb]
  have hG : (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 = Gm x := by
    ext a b
    simp [Gm, CoverOB1.frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]
    ring
  rw [hG]

theorem inner_emb_sub {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (v : Fin 3 → ℝ) (i j : Fin 7) :
    ⟪x i - x j, emb (frameE x 1 0 2 6) v⟫ = ((Gm x) *ᵥ v) ⬝ᵥ (Yf x i - Yf x j) := by
  have hsub : x i - x j = (x i - x 1) - (x j - x 1) := by abel
  rw [hsub, inner_sub_left, inner_emb_frameE H hE v i, inner_emb_frameE H hE v j,
    dotProduct_sub]

/-- Any Q4 cell with a nonempty interior point `a` and closure points `g, g'` satisfies the
Q4 diagonal-form dichotomy when `¬ IsRupert`. -/
theorem q4_diag_dichotomy_of_not_rupert {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD s0x_S24 c U Dn) {a g g' : ℝ³} (ha : CellAt F U Dn a)
    (hg : CellLe F U Dn g) (hg' : CellLe F U Dn g') (hnot : ¬ IsRupert (univ.image x)) :
    (∀ p ∈ diagPairs, 0 ≤ ⟪x (c p.1) - x (c p.2), g⟫) ∨
      (∀ p ∈ diagPairs, ⟪x (c p.1) - x (c p.2), g'⟫ ≤ 0) := by
  by_contra h
  simp only [not_or, not_forall, not_le] at h
  obtain ⟨⟨p, hp, hlt⟩, ⟨q, hq, hgt⟩⟩ := h
  exact hnot (isRupert_of_closedCell_q4 F (inj_of_fac24 F) hc hcyc ha hg hg' ⟨p, hp, hlt⟩ ⟨q, hq, hgt⟩)

/-! ### 2. Instance I2 (`c0264`, `U = {2, 3, 7, 8}`, `Dn = {0, 4, 5}`, `rA = (p, W, 0)`) -/

def cI2 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def U_I2 : Finset (Fin 9) := {2, 3, 7, 8}
def Dn_I2 : Finset (Fin 9) := {0, 4, 5}

theorem cyc_I2 : S0xCycUD s0x_S24 cI2 U_I2 Dn_I2 := by decide
theorem inj_cI2 : Function.Injective cI2 := by
  intro a b h; revert a b h; decide

noncomputable def rA_Y (x : Fin 7 → ℝ³) : Fin 3 → ℝ :=
  ![Yf x 3 0, Yf x 3 1 + Yf x 3 2 - 1, 0]

noncomputable def rA (x : Fin 7 → ℝ³) : ℝ³ :=
  emb (frameE x 1 0 2 6) (rA_Y x)

theorem rA_eq {x : Fin 7 → ℝ³} {s t : ℝ} (_H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0) :
    rA x = (x 3 - x 1) + (Yf x 3 2 - 1) • (x 2 - x 1) - (Yf x 3 2) • (x 6 - x 1) := by
  have h3 : x 3 - x 1 = emb (frameE x 1 0 2 6) (Yf x 3) := by
    rw [sub_eq_iff_eq_add']
    exact frame_eq x 1 0 2 6 hE 3
  rw [rA, emb_frameE_eq, h3, emb_frameE_eq]
  ext k
  simp [rA_Y, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem fac_eval_Yf {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hi : x i - x 1 = emb (frameE x 1 0 2 6) (Yf x i) := by
    rw [sub_eq_iff_eq_add']
    exact frame_eq x 1 0 2 6 hE i
  have h := congrArg (fun v => ⟪F.N t, v⟫) hi
  rw [emb_frameE_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub, F.inner_sub] at h
  exact h

/-- On all of R0 (`TailCtx` + `r < 1`), `rA x` lies in the closed cell of `I2` (`CellLe F U_I2 Dn_I2 (rA x)`),
with `⟪F.N 0, rA x⟫ = 0`, `⟪F.N 7, rA x⟫ = 0`, and strict signs on `{2, 3, 8, 4, 5}`. -/
theorem rA_cellLe_I2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) :
    CellLe F U_I2 Dn_I2 (rA x) ∧ ⟪F.N 0, rA x⟫ = 0 ∧ ⟪F.N 7, rA x⟫ = 0 ∧
      0 < ⟪F.N 2, rA x⟫ ∧ 0 < ⟪F.N 3, rA x⟫ ∧ 0 < ⟪F.N 8, rA x⟫ ∧
      ⟪F.N 4, rA x⟫ < 0 ∧ ⟪F.N 5, rA x⟫ < 0 := by
  have hE := frameE_det_ne_of_fac F
  have hrA := rA_eq C.facts hE
  have h0 : ⟪F.N 0, rA x⟫ = 0 := by
    have ev3 := fac_eval_Yf F 0 3
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at ev3
    rw [hrA, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      F.inner_sub, F.inner_sub, F.inner_sub, F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
    linarith
  have h7 : ⟪F.N 7, rA x⟫ = 0 := by
    rw [hrA, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      F.inner_sub, F.inner_sub, F.inner_sub,
      F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    ring
  have h8 : 0 < ⟪F.N 8, rA x⟫ := by
    have e8 : ⟪F.N 8, rA x⟫ = (1 - Yf x 3 2) * (-F.f 8 (x 2)) := by
      rw [hrA, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub,
        F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
      ring
    rw [e8]
    exact mul_pos (sub_pos.mpr hr1) (neg_pos.mpr (F.neg 8 2 (by decide)))
  have h3 : 0 < ⟪F.N 3, rA x⟫ := by
    have e3 : ⟪F.N 3, rA x⟫ = (1 - Yf x 3 2) * (-F.f 3 (x 2)) + Yf x 3 2 * (-F.f 3 (x 6)) := by
      rw [hrA, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub, F.zero 3 3 (by decide)]
      ring
    rw [e3]
    nlinarith [mul_pos (sub_pos.mpr hr1) (neg_pos.mpr (F.neg 3 2 (by decide))),
      mul_pos C.facts.p32 (neg_pos.mpr (F.neg 3 6 (by decide)))]
  have h5 : ⟪F.N 5, rA x⟫ < 0 := by
    have ev3 := fac_eval_Yf F 5 3
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at ev3
    have e5 : ⟪F.N 5, rA x⟫ = Yf x 3 0 * F.f 5 (x 0) := by
      rw [hrA, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub,
        F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
      linarith
    rw [e5]
    exact mul_neg_of_pos_of_neg C.facts.p30 (F.neg 5 0 (by decide))
  have h2 : 0 < ⟪F.N 2, rA x⟫ := by
    have ev3 := fac_eval_Yf F 2 3
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev3
    have e2 : ⟪F.N 2, rA x⟫ = (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) * (-F.f 2 (x 1)) := by
      rw [hrA, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub, F.zero 2 2 (by decide)]
      linarith
    rw [e2]
    have hsum : 0 < Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1 := by
      linarith [C.facts.p30, C.facts.p32, C.hq1]
    exact mul_pos hsum (neg_pos.mpr (F.neg 2 1 (by decide)))
  have h4 : ⟪F.N 4, rA x⟫ < 0 := by
    have ev4 := fac_eval_Yf F 4 4
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at ev4
    have hE23 : ⟪F.N 4, x 2 - x 3⟫ = F.f 4 (x 2) - F.f 4 (x 3) := F.inner_sub 4 2 3
    have hrA4 : ⟪F.N 4, rA x⟫ = F.f 4 (x 3) + (Yf x 3 2 - 1) * F.f 4 (x 2) := by
      rw [hrA, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub, F.zero 4 6 (by decide)]
      ring
    have key' : Yf x 4 1 * (-⟪F.N 4, rA x⟫) =
        Yf x 4 1 * ⟪F.N 4, x 2 - x 3⟫ +
          Yf x 3 2 * (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) * (-F.f 4 (x 1)) := by
      rw [hrA4, hE23]
      linear_combination (Yf x 3 2) * ev4
    have hpos : 0 < Yf x 4 1 * (-⟪F.N 4, rA x⟫) := by
      rw [key']
      have h1 : 0 < Yf x 4 1 * ⟪F.N 4, x 2 - x 3⟫ := mul_pos C.facts.p41 C.hE
      have h2' : 0 < Yf x 3 2 * (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) * (-F.f 4 (x 1)) :=
        mul_pos (mul_pos C.facts.p32 (by linarith [C.hA4, C.facts.p41]))
          (neg_pos.mpr (F.neg 4 1 (by decide)))
      linarith
    have hneg : 0 < -⟪F.N 4, rA x⟫ := (mul_pos_iff_of_pos_left C.facts.p41).mp hpos
    linarith
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_⟩, h0, h7, h2, h3, h8, h4, h5⟩
  · simp only [U_I2, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> linarith
  · simp only [Dn_I2, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> linarith

/-- Nonemptiness of the `I2` cell on ALL of R0 via `rA x + ε • (x 6 - x 0)`. -/
theorem rA_tilt_cellAt_I2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) :
    ∃ a : ℝ³, CellAt F U_I2 Dn_I2 a := by
  obtain ⟨_, h0, h7, h2, h3, h8, h4, h5⟩ := rA_cellLe_I2 C hr1
  set d := x 6 - x 0
  have hd0 : ⟪F.N 0, d⟫ < 0 := by
    rw [F.inner_sub 0 6 0, F.zero 0 0 (by decide), sub_zero]
    exact F.neg 0 6 (by decide)
  have hd7 : 0 < ⟪F.N 7, d⟫ := by
    rw [F.inner_sub 7 6 0, F.zero 7 6 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 7 0 (by decide))
  have hex : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ⟪F.N 2, rA x + ε • d⟫ ∧ 0 < ⟪F.N 3, rA x + ε • d⟫ ∧
      0 < ⟪F.N 7, rA x + ε • d⟫ ∧ 0 < ⟪F.N 8, rA x + ε • d⟫ ∧
      ⟪F.N 0, rA x + ε • d⟫ < 0 ∧ ⟪F.N 4, rA x + ε • d⟫ < 0 ∧
      ⟪F.N 5, rA x + ε • d⟫ < 0 := by
    have efun : ∀ N : ℝ³, Continuous (fun ε : ℝ => ⟪N, rA x + ε • d⟫) := fun N => by
      simp only [inner_add_right, inner_smul_right]
      fun_prop
    have p2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 2, rA x + ε • d⟫ :=
      continuousWithinAt_const.eventually_lt (efun (F.N 2)).continuousAt.continuousWithinAt (by simpa using h2)
    have p3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 3, rA x + ε • d⟫ :=
      continuousWithinAt_const.eventually_lt (efun (F.N 3)).continuousAt.continuousWithinAt (by simpa using h3)
    have p8 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 8, rA x + ε • d⟫ :=
      continuousWithinAt_const.eventually_lt (efun (F.N 8)).continuousAt.continuousWithinAt (by simpa using h8)
    have p4 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪F.N 4, rA x + ε • d⟫ < 0 :=
      (efun (F.N 4)).continuousAt.continuousWithinAt.eventually_lt continuousWithinAt_const (by simpa using h4)
    have p5 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪F.N 5, rA x + ε • d⟫ < 0 :=
      (efun (F.N 5)).continuousAt.continuousWithinAt.eventually_lt continuousWithinAt_const (by simpa using h5)
    have p7 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 7, rA x + ε • d⟫ := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [inner_add_right, inner_smul_right, h7, zero_add]
      exact mul_pos hε hd7
    have p0 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪F.N 0, rA x + ε • d⟫ < 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [inner_add_right, inner_smul_right, h0, zero_add]
      exact mul_neg_of_pos_of_neg hε hd0
    exact p2.and (p3.and (p7.and (p8.and (p0.and (p4.and p5)))))
  obtain ⟨ε, h2', h3', h7', h8', h0', h4', h5'⟩ := hex.exists
  refine ⟨rA x + ε • d, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [U_I2, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · simp only [Dn_I2, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption

/-- **Instance I2** (`c0264 U2378 D045`): on ALL of R0, `¬ IsRupert` forces the Q4 diagonal-form
dichotomy at `rA = (p, q + r - 1, 0)` in the frame Gram matrix `Gm x`. -/
theorem tailR0_I2_gram {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hnot : ¬ IsRupert (univ.image x)) :
    (∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2))) ∨
      (∀ p ∈ diagPairs, ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) ≤ 0) := by
  have hE := frameE_det_ne_of_fac F
  obtain ⟨a, ha⟩ := rA_tilt_cellAt_I2 C hr1
  have hg := (rA_cellLe_I2 C hr1).1
  have hq4 := q4_diag_dichotomy_of_not_rupert F inj_cI2 cyc_I2 ha hg hg hnot
  simpa only [rA, inner_emb_sub C.facts hE (rA_Y x)] using hq4

/-! ### 3. Instance I1 (`c0536`, `U = {1, 2, 6, 7}`, `Dn = {3, 4, 8}`) -/

def cI1 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
def U_I1 : Finset (Fin 9) := {1, 2, 6, 7}
def Dn_I1 : Finset (Fin 9) := {3, 4, 8}

theorem cyc_I1 : S0xCycUD s0x_S24 cI1 U_I1 Dn_I1 := by decide
theorem inj_cI1 : Function.Injective cI1 := by
  intro a b h; revert a b h; decide

/-- **Instance I1** (`c0536 U1267 D348`): given cell nonemptiness (`ha`) and a closure point
`emb (frameE x 1 0 2 6) v` (`hg`), `¬ IsRupert` forces the Q4 diagonal-form dichotomy at `v`
in `Gm x`. -/
theorem tailR0_I1_gram {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) {a : ℝ³} {v : Fin 3 → ℝ}
    (ha : CellAt F U_I1 Dn_I1 a) (hg : CellLe F U_I1 Dn_I1 (emb (frameE x 1 0 2 6) v))
    (hnot : ¬ IsRupert (univ.image x)) :
    (∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ v) ⬝ᵥ (Yf x (cI1 p.1) - Yf x (cI1 p.2))) ∨
      (∀ p ∈ diagPairs, ((Gm x) *ᵥ v) ⬝ᵥ (Yf x (cI1 p.1) - Yf x (cI1 p.2)) ≤ 0) := by
  have hE := frameE_det_ne_of_fac F
  have hq4 := q4_diag_dichotomy_of_not_rupert F inj_cI1 cyc_I1 ha hg hg hnot
  simpa only [inner_emb_sub C.facts hE v] using hq4

/-! ### 4. Instance I3 (`c02164`, `U = {2, 3, 5, 8}`, `Dn = {0, 1, 4}`) -/

def cI3 : ZMod 5 → Fin 7 := ![0, 2, 1, 6, 4]
def U_I3 : Finset (Fin 9) := {2, 3, 5, 8}
def Dn_I3 : Finset (Fin 9) := {0, 1, 4}

theorem cyc_I3 : S0xCycUD s0x_S24 cI3 U_I3 Dn_I3 := by decide
theorem inj_cI3 : Function.Injective cI3 := by
  intro a b h; revert a b h; decide

/-- **Instance I3** (`c02164 U2358 D014`): given cell nonemptiness (`ha`) and a closure point
`emb (frameE x 1 0 2 6) v` (`hu`), `¬ IsRupert` forces the Gram-row depth sequence
`i ↦ ((Gm x) *ᵥ v) ⬝ᵥ Yf x (cI3 i)` not to be robustly unimodal (`¬ RobUni`). -/
theorem tailR0_I3_gram {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) {a : ℝ³} {v : Fin 3 → ℝ}
    (ha : CellAt F U_I3 Dn_I3 a) (hu : CellLe F U_I3 Dn_I3 (emb (frameE x 1 0 2 6) v))
    (hnot : ¬ IsRupert (univ.image x)) :
    ¬ RobUni (fun i : ZMod 5 => ((Gm x) *ᵥ v) ⬝ᵥ Yf x (cI3 i)) := by
  have hE := frameE_det_ne_of_fac F
  intro hR
  apply hnot
  refine isRupert_of_closedCell (by norm_num) F (inj_of_fac24 F) inj_cI3 cyc_I3 ha hu ?_
  have hshift : ∀ i : ZMod 5, ⟪x (cI3 i), emb (frameE x 1 0 2 6) v⟫ =
      ((Gm x) *ᵥ v) ⬝ᵥ Yf x (cI3 i) + ⟪x 1, emb (frameE x 1 0 2 6) v⟫ := by
    intro i
    rw [← inner_emb_frameE C.facts hE v (cI3 i), inner_sub_left]
    ring
  intro B b c d hb hbc hcd hd ⟨h1, h2, h3, h4⟩
  simp only [hshift] at h1 h2 h3 h4
  exact hR B b c d hb hbc hcd hd ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 5. Instance I4 (`c01234`, `U = {0, 3, 6}`, `Dn = {1, 4, 5, 7, 8}`) -/

def U_I4 : Finset (Fin 9) := {0, 3, 6}
def Dn_I4 : Finset (Fin 9) := {1, 4, 5, 7, 8}

theorem inj_cI60 : Function.Injective cI60 := by
  intro a b h; revert a b h; decide

/-- **Instance I4** (`c01234 U036 D14578`): given cell nonemptiness (`ha`) and a closure point
`emb (frameE x 1 0 2 6) v` (`hu`, e.g. `r6|8`), `¬ IsRupert` forces the Gram-row depth sequence
`i ↦ ((Gm x) *ᵥ v) ⬝ᵥ Yf x (cI60 i)` not to be robustly unimodal (`¬ RobUni`). -/
theorem tailR0_I4_gram {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) {a : ℝ³} {v : Fin 3 → ℝ}
    (ha : CellAt F U_I4 Dn_I4 a) (hu : CellLe F U_I4 Dn_I4 (emb (frameE x 1 0 2 6) v))
    (hnot : ¬ IsRupert (univ.image x)) :
    ¬ RobUni (fun i : ZMod 5 => ((Gm x) *ᵥ v) ⬝ᵥ Yf x (cI60 i)) := by
  have hE := frameE_det_ne_of_fac F
  intro hR
  apply hnot
  refine isRupert_of_closedCell (by norm_num) F (inj_of_fac24 F) inj_cI60 cyc60 ha hu ?_
  have hshift : ∀ i : ZMod 5, ⟪x (cI60 i), emb (frameE x 1 0 2 6) v⟫ =
      ((Gm x) *ᵥ v) ⬝ᵥ Yf x (cI60 i) + ⟪x 1, emb (frameE x 1 0 2 6) v⟫ := by
    intro i
    rw [← inner_emb_frameE C.facts hE v (cI60 i), inner_sub_left]
    ring
  intro B b c d hb hbc hcd hd ⟨h1, h2, h3, h4⟩
  simp only [hshift] at h1 h2 h3 h4
  exact hR B b c d hb hbc hcd hd ⟨by linarith, by linarith, by linarith, by linarith⟩

end Minimality.TailR0Cells
