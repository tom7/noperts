module

public import Minimality.TailR0Rows

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-!
# s594: facet-wall 5-gon closers on R0 (Carbon A290 Family C, A291 c02164 facet-8 wall)

* `gram5_notRobUni`: any 5-gon closed cell (nonempty open cell, closure point `emb v`) turns
  `¬ IsRupert` into `¬ RobUni` of the Gram depths `(Gm x *ᵥ v) ⬝ᵥ Yf x (c i)`.
* Facet-8 wall of `c02164` (`TailR0Cells.I3`): `v8 lam = (-p, lam, 1 - r)`; the open cell is
  nonempty on all of R0 (`cellAt_I3_R0`, tilt of `x2 - x1` along `x6 - x0`), and `v8 lam` is a
  closure point once `lam >= 0` and the facet-2 / facet-3 guards hold (`cellLe_I3_v8`).
* Facet-126 wall `w126 u = (0, 1, u)`: 5-gons `C04625` (`cW04625`) and `C25346` (`cW25346`); facings
  7, 8, 5 are automatic, the guards are facets 2, 3, 4, 6.
* `R0WedgeGap5`: `R0WedgeGap` with these closers as extra hypotheses; `r0WedgeGap_of_gap5`.
-/

namespace Minimality.TailR0Walls

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.Q4Conic
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailR0Wedge Minimality.T24.Corner Minimality.TailR0Cells
  Minimality.TailCornerAP Minimality.TailFlipFacet Minimality.TailLam2Split Minimality.TailClassA
  Minimality.TailClassALits Minimality.TailRowsC Minimality.TailR0Rows

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ### 0. Generic -/

/-- Any 5-gon closed cell: nonempty open cell + closure point `emb v` + `¬ IsRupert` give
`¬ RobUni` of the Gram depths at `v`. -/
theorem gram5_notRobUni (C : TailCtx x F s t) {c : ZMod 5 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn) {a : ℝ³} {v : Fin 3 → ℝ}
    (ha : CellAt F U Dn a) (hu : CellLe F U Dn (emb (frameE x 1 0 2 6) v))
    (hnot : ¬ IsRupert (univ.image x)) :
    ¬ RobUni (fun i : ZMod 5 => ((Gm x) *ᵥ v) ⬝ᵥ Yf x (c i)) := by
  have hE := frameE_det_ne_of_fac F
  intro hR
  apply hnot
  refine isRupert_of_closedCell (by norm_num) F (inj_of_fac24 F) hc hcyc ha hu ?_
  have hshift : ∀ i : ZMod 5, ⟪x (c i), emb (frameE x 1 0 2 6) v⟫ =
      ((Gm x) *ᵥ v) ⬝ᵥ Yf x (c i) + ⟪x 1, emb (frameE x 1 0 2 6) v⟫ := by
    intro i
    rw [← inner_emb_frameE C.facts hE v (c i), inner_sub_left]
    ring
  intro B b c' d hb hbc hcd hd ⟨h1, h2, h3, h4⟩
  simp only [hshift] at h1 h2 h3 h4
  exact hR B b c' d hb hbc hcd hd ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Facet value at a frame point. -/
theorem inner_N_emb (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 3 → ℝ) :
    ⟪F.N t, emb (frameE x 1 0 2 6) v⟫ =
      v 0 * (F.f t (x 0) - F.f t (x 1)) + v 1 * (F.f t (x 2) - F.f t (x 1)) +
      v 2 * (F.f t (x 6) - F.f t (x 1)) := by
  rw [emb_frameE_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub]

/-- A290 R0-1: `p + r > 1` on R0 (`(1 - c)(p + r - 1) = (1 - r)(a + c - 1)`). -/
theorem pr_gt_one (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hD : Dcls x = 0) :
    1 < Yf x 3 0 + Yf x 3 2 := by
  have H : Facts (Yf x) s t := C.facts
  have hD0 : Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) = 0 := by
    rwa [Dcls_eq H] at hD
  have ha : 0 < Yf x 4 0 := by linarith [C.hA4, H.p40]
  have hc1 : 0 < 1 - Yf x 4 2 := by
    have h : 0 < Yf x 3 0 * (1 - Yf x 4 2) := by
      nlinarith [mul_pos ha (sub_pos.2 hr1)]
    exact (pos_iff_pos_of_mul_pos h).1 H.p30
  have key : (1 - Yf x 4 2) * (Yf x 3 0 + Yf x 3 2 - 1) =
      (1 - Yf x 3 2) * (Yf x 4 0 + Yf x 4 2 - 1) := by
    linear_combination (-1 : ℝ) * hD0
  have h : 0 < (1 - Yf x 4 2) * (Yf x 3 0 + Yf x 3 2 - 1) := by
    rw [key]; exact mul_pos (by linarith) (by linarith [C.hA4])
  have := (pos_iff_pos_of_mul_pos h).1 hc1
  linarith

/-! ### 1. Facet-8 wall of `c02164` (`I3`) -/

/-- `v8 lam = (-p, lam, 1 - r) = -(x3 - x6) + (q + lam) (x2 - x1)`. -/
noncomputable def v8 (x : Fin 7 → ℝ³) (lam : ℝ) : Fin 3 → ℝ := ![-Yf x 3 0, lam, 1 - Yf x 3 2]

/-- The open cell of `I3` is nonempty on all of R0: tilt `x2 - x1` along `x6 - x0`. -/
theorem cellAt_I3_R0 (C : TailCtx x F s t) (hp : Yf x 3 0 < Yf x 4 0) (hD : Dcls x = 0) :
    ∃ a : ℝ³, CellAt F U_I3 Dn_I3 a := by
  have h3 := n3_x21 C hp hD
  have h8 := n8_x21 C hp hD
  have h4 := n4_x21 C
  refine cellAt_of_tilt F (g := x 2 - x 1) (d := x 6 - x 0) (fun t ht => ?_) (fun t ht => ?_)
  · simp only [U_I3, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · left; rw [F.inner_sub, F.zero 2 2 (by decide)]; linarith [F.neg 2 1 (by decide)]
    · left; exact h3
    · right
      refine ⟨by rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide)]; ring, ?_⟩
      rw [F.inner_sub, F.zero 5 6 (by decide)]; linarith [F.neg 5 0 (by decide)]
    · right
      refine ⟨h8, ?_⟩
      rw [F.inner_sub, F.zero 8 6 (by decide)]; linarith [F.neg 8 0 (by decide)]
  · simp only [Dn_I3, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · right
      refine ⟨by rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]; ring, ?_⟩
      rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 6 (by decide)]
    · left; rw [F.inner_sub, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
    · left; exact h4

/-- Facings of `v8 lam` that hold on all of R0 (`lam >= 0`): facet 8 zero, 5 up, 0, 1, 4 down. -/
theorem v8_facets (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hp : Yf x 3 0 < Yf x 4 0)
    (hD : Dcls x = 0) {lam : ℝ} (hl : 0 ≤ lam) :
    ⟪F.N 8, emb (frameE x 1 0 2 6) (v8 x lam)⟫ = 0 ∧
      0 < ⟪F.N 5, emb (frameE x 1 0 2 6) (v8 x lam)⟫ ∧
      ⟪F.N 0, emb (frameE x 1 0 2 6) (v8 x lam)⟫ < 0 ∧
      ⟪F.N 1, emb (frameE x 1 0 2 6) (v8 x lam)⟫ ≤ 0 ∧
      ⟪F.N 4, emb (frameE x 1 0 2 6) (v8 x lam)⟫ < 0 := by
  have H : Facts (Yf x) s t := C.facts
  have hpr := pr_gt_one C hr1 hD
  simp only [inner_N_emb, v8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have ev3 := fac_eval_Yf F 8 3
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at ev3
    have h8 := n8_x21 C hp hD
    rw [F.inner_sub] at h8
    rw [F.zero 8 6 (by decide)]
    linear_combination ev3 + (lam + Yf x 3 1) * h8
  · rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    nlinarith [mul_pos H.p30 (by linarith [F.neg 5 0 (by decide)] : (0:ℝ) < -F.f 5 (x 0))]
  · rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
    nlinarith [mul_pos (sub_pos.2 hr1) (by linarith [F.neg 0 6 (by decide)] : (0:ℝ) < -F.f 0 (x 6))]
  · rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    nlinarith [mul_nonneg hl (by linarith [F.neg 1 2 (by decide)] : (0:ℝ) ≤ -F.f 1 (x 2))]
  · have h4 := n4_x21 C
    rw [F.inner_sub] at h4
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
    nlinarith [mul_pos (by linarith : (0:ℝ) < Yf x 3 0 + Yf x 3 2 - 1)
      (by linarith [F.neg 4 1 (by decide)] : (0:ℝ) < -F.f 4 (x 1)),
      mul_nonneg hl (by linarith : (0:ℝ) ≤ -(F.f 4 (x 2) - F.f 4 (x 1)))]

/-- `v8 lam` is a closure point of `I3` given `lam >= 0` and the facet-2 / facet-3 guards. -/
theorem cellLe_I3_v8 (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hp : Yf x 3 0 < Yf x 4 0)
    (hD : Dcls x = 0) {lam : ℝ} (hl : 0 ≤ lam)
    (g2 : 0 ≤ ⟪F.N 2, emb (frameE x 1 0 2 6) (v8 x lam)⟫)
    (g3 : 0 ≤ ⟪F.N 3, emb (frameE x 1 0 2 6) (v8 x lam)⟫) :
    CellLe F U_I3 Dn_I3 (emb (frameE x 1 0 2 6) (v8 x lam)) := by
  obtain ⟨f8, f5, f0, f1, f4⟩ := v8_facets C hr1 hp hD hl
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · simp only [U_I3, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> linarith
  · simp only [Dn_I3, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> linarith

/-! ### 2. Facet-126 wall: `C04625` (`cW04625`) and `C25346` (`cW25346`) -/

/-- `w126 u = (0, 1, u) = (x2 - x1) + u (x6 - x1)`. -/
noncomputable def w126 (u : ℝ) : Fin 3 → ℝ := ![0, 1, u]

def cW04625 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
def U_A : Finset (Fin 9) := {3, 6, 7, 8}
def Dn_A : Finset (Fin 9) := {2, 4, 5}
theorem cyc_A : S0xCycUD s0x_S24 cW04625 U_A Dn_A := by decide
theorem inj_cW04625 : Function.Injective cW04625 := by
  intro a b h; revert a b h; decide

def cW25346 : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def U_B : Finset (Fin 9) := {6, 7, 8}
def Dn_B : Finset (Fin 9) := {2, 3, 4, 5}
theorem cyc_B : S0xCycUD s0x_S24 cW25346 U_B Dn_B := by decide
theorem inj_cW25346 : Function.Injective cW25346 := by
  intro a b h; revert a b h; decide

/-- Automatic facings on the facet-126 wall (`u >= 0`, resp. `u > 0` for strict facet 8). -/
theorem w126_facets (C : TailCtx x F s t) (hp : Yf x 3 0 < Yf x 4 0) (hD : Dcls x = 0)
    {u : ℝ} (hu : 0 ≤ u) :
    ⟪F.N 5, emb (frameE x 1 0 2 6) (w126 u)⟫ = 0 ∧
      0 < ⟪F.N 7, emb (frameE x 1 0 2 6) (w126 u)⟫ ∧
      ⟪F.N 8, emb (frameE x 1 0 2 6) (w126 u)⟫ = u * (-F.f 8 (x 1)) ∧
      0 < -F.f 8 (x 1) := by
  have h8 := n8_x21 C hp hD
  rw [F.inner_sub] at h8
  simp only [inner_N_emb, w126, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, by linarith [F.neg 8 1 (by decide)]⟩
  · rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
  · rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    nlinarith [mul_nonneg hu (by linarith [F.neg 7 1 (by decide)] : (0:ℝ) ≤ -F.f 7 (x 1)),
      F.neg 7 1 (by decide)]
  · rw [F.zero 8 6 (by decide)]
    linear_combination h8

theorem x01_N5 : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
  rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]

/-- `C04625`: strict guards at some `u' > 0` give a nonempty open cell. -/
theorem cellAt_A (C : TailCtx x F s t) (hp : Yf x 3 0 < Yf x 4 0) (hD : Dcls x = 0)
    {u : ℝ} (hu : 0 < u)
    (g2 : ⟪F.N 2, emb (frameE x 1 0 2 6) (w126 u)⟫ < 0)
    (g3 : 0 < ⟪F.N 3, emb (frameE x 1 0 2 6) (w126 u)⟫)
    (g4 : ⟪F.N 4, emb (frameE x 1 0 2 6) (w126 u)⟫ < 0)
    (g6 : 0 < ⟪F.N 6, emb (frameE x 1 0 2 6) (w126 u)⟫) :
    ∃ a : ℝ³, CellAt F U_A Dn_A a := by
  obtain ⟨f5, f7, f8, h81⟩ := w126_facets C hp hD hu.le
  refine cellAt_of_tilt F (g := emb (frameE x 1 0 2 6) (w126 u)) (d := x 0 - x 1)
    (fun t ht => ?_) (fun t ht => ?_)
  · simp only [U_A, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · left; exact g3
    · left; exact g6
    · left; exact f7
    · left; rw [f8]; exact mul_pos hu h81
  · simp only [Dn_A, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · left; exact g2
    · left; exact g4
    · right; exact ⟨f5, x01_N5⟩

theorem cellLe_A (C : TailCtx x F s t) (hp : Yf x 3 0 < Yf x 4 0) (hD : Dcls x = 0)
    {u : ℝ} (hu : 0 ≤ u)
    (g2 : ⟪F.N 2, emb (frameE x 1 0 2 6) (w126 u)⟫ ≤ 0)
    (g3 : 0 ≤ ⟪F.N 3, emb (frameE x 1 0 2 6) (w126 u)⟫)
    (g4 : ⟪F.N 4, emb (frameE x 1 0 2 6) (w126 u)⟫ ≤ 0)
    (g6 : 0 ≤ ⟪F.N 6, emb (frameE x 1 0 2 6) (w126 u)⟫) :
    CellLe F U_A Dn_A (emb (frameE x 1 0 2 6) (w126 u)) := by
  obtain ⟨f5, f7, f8, h81⟩ := w126_facets C hp hD hu
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · simp only [U_A, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact g3
    · exact g6
    · exact f7.le
    · rw [f8]; exact mul_nonneg hu h81.le
  · simp only [Dn_A, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact g2
    · exact g4
    · exact f5.le

/-- `C25346`: strict guards at some `u' > 0` give a nonempty open cell. -/
theorem cellAt_B (C : TailCtx x F s t) (hp : Yf x 3 0 < Yf x 4 0) (hD : Dcls x = 0)
    {u : ℝ} (hu : 0 < u)
    (g2 : ⟪F.N 2, emb (frameE x 1 0 2 6) (w126 u)⟫ < 0)
    (g3 : ⟪F.N 3, emb (frameE x 1 0 2 6) (w126 u)⟫ < 0)
    (g4 : ⟪F.N 4, emb (frameE x 1 0 2 6) (w126 u)⟫ < 0)
    (g6 : 0 < ⟪F.N 6, emb (frameE x 1 0 2 6) (w126 u)⟫) :
    ∃ a : ℝ³, CellAt F U_B Dn_B a := by
  obtain ⟨f5, f7, f8, h81⟩ := w126_facets C hp hD hu.le
  refine cellAt_of_tilt F (g := emb (frameE x 1 0 2 6) (w126 u)) (d := x 0 - x 1)
    (fun t ht => ?_) (fun t ht => ?_)
  · simp only [U_B, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · left; exact g6
    · left; exact f7
    · left; rw [f8]; exact mul_pos hu h81
  · simp only [Dn_B, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · left; exact g2
    · left; exact g3
    · left; exact g4
    · right; exact ⟨f5, x01_N5⟩

theorem cellLe_B (C : TailCtx x F s t) (hp : Yf x 3 0 < Yf x 4 0) (hD : Dcls x = 0)
    {u : ℝ} (hu : 0 ≤ u)
    (g2 : ⟪F.N 2, emb (frameE x 1 0 2 6) (w126 u)⟫ ≤ 0)
    (g3 : ⟪F.N 3, emb (frameE x 1 0 2 6) (w126 u)⟫ ≤ 0)
    (g4 : ⟪F.N 4, emb (frameE x 1 0 2 6) (w126 u)⟫ ≤ 0)
    (g6 : 0 ≤ ⟪F.N 6, emb (frameE x 1 0 2 6) (w126 u)⟫) :
    CellLe F U_B Dn_B (emb (frameE x 1 0 2 6) (w126 u)) := by
  obtain ⟨f5, f7, f8, h81⟩ := w126_facets C hp hD hu
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · simp only [U_B, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact g6
    · exact f7.le
    · rw [f8]; exact mul_nonneg hu h81.le
  · simp only [Dn_B, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact g2
    · exact g3
    · exact g4
    · exact f5.le

/-! ### 3. The sharpened gap -/

/-- Facet value at the facet-126 wall point `w126 u`. -/
noncomputable def fw126 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (u : ℝ) : ℝ :=
  ⟪F.N k, emb (frameE x 1 0 2 6) (w126 u)⟫

/-- Facet value at the facet-8 wall point `v8 lam`. -/
noncomputable def fv8 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (lam : ℝ) : ℝ :=
  ⟪F.N k, emb (frameE x 1 0 2 6) (v8 x lam)⟫

/-- `R0WedgeGap` with the facet-wall 5-gon closers (`c02164` on the facet-8 wall, `C04625` and
`C25346` on the facet-126 wall, `c01234` at any closure point) as extra hypotheses. -/
def R0WedgeGap5 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      ¬ CellK2 x → 0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → 0 ≤ Lam2 x →
      ¬ IsRupert (univ.image x) →
      0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫ → 0 ≤ ⟪x 0 - x 4, x 3 - x 6⟫ →
      0 < ⟪x 2 - x 0, x 3 - x 6⟫ → 0 < ⟪x 3 - x 2, x 3 - x 6⟫ →
      (∀ q ∈ diagPairs, ⟪x (cI2 q.1) - x (cI2 q.2), rA x⟫ ≤ 0) →
      (∀ q ∈ diagPairs, 0 ≤ ⟪x (cI1 q.1) - x (cI1 q.2), V47 x⟫) →
      (∀ q ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x (cI1 q.1) - Yf x (cI1 q.2))) →
      -- c02164 on the facet-8 wall
      (∀ lam : ℝ, 0 ≤ lam → 0 ≤ fv8 x F 2 lam → 0 ≤ fv8 x F 3 lam →
        ¬ RobUni (fun i : ZMod 5 => ((Gm x) *ᵥ v8 x lam) ⬝ᵥ Yf x (cI3 i))) →
      -- C04625 on the facet-126 wall (strict guards at some u', weak guards at u)
      (∀ u' u : ℝ, 0 < u' → fw126 x F 2 u' < 0 → 0 < fw126 x F 3 u' → fw126 x F 4 u' < 0 →
        0 < fw126 x F 6 u' → 0 ≤ u → fw126 x F 2 u ≤ 0 → 0 ≤ fw126 x F 3 u → fw126 x F 4 u ≤ 0 →
        0 ≤ fw126 x F 6 u → ¬ RobUni (fun i : ZMod 5 => ((Gm x) *ᵥ w126 u) ⬝ᵥ Yf x (cW04625 i))) →
      -- C25346 on the facet-126 wall
      (∀ u' u : ℝ, 0 < u' → fw126 x F 2 u' < 0 → fw126 x F 3 u' < 0 → fw126 x F 4 u' < 0 →
        0 < fw126 x F 6 u' → 0 ≤ u → fw126 x F 2 u ≤ 0 → fw126 x F 3 u ≤ 0 → fw126 x F 4 u ≤ 0 →
        0 ≤ fw126 x F 6 u → ¬ RobUni (fun i : ZMod 5 => ((Gm x) *ᵥ w126 u) ⬝ᵥ Yf x (cW25346 i))) →
      -- c01234 (`TailR0Cells.I4`) at any closure point, once its open cell is nonempty
      ((∃ a, CellAt F U_I4 Dn_I4 a) → ∀ v : Fin 3 → ℝ,
        CellLe F U_I4 Dn_I4 (emb (frameE x 1 0 2 6) v) →
        ¬ RobUni (fun i : ZMod 5 => ((Gm x) *ᵥ v) ⬝ᵥ Yf x (cI60 i))) → False

theorem r0WedgeGap_of_gap5 (h : R0WedgeGap5) : R0WedgeGap := by
  intro x F s t hdom hT h0 hD hK hL hp hL2 hnot f01 f04 f02 f23 hB hA hW
  have C := tailCtx_of hdom hT
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 h0
  refine h x F s t hdom hT h0 hD hK hL hp hL2 hnot f01 f04 f02 f23 hB hA hW ?_ ?_ ?_ ?_
  · intro lam hl g2 g3
    obtain ⟨a, ha⟩ := cellAt_I3_R0 C hp hD
    exact tailR0_I3_gram C ha (cellLe_I3_v8 C hr1 hp hD hl g2 g3) hnot
  · intro u' u hu' a2 a3 a4 a6 hu b2 b3 b4 b6
    obtain ⟨a, ha⟩ := cellAt_A C hp hD hu' a2 a3 a4 a6
    exact gram5_notRobUni C inj_cW04625 cyc_A ha (cellLe_A C hp hD hu b2 b3 b4 b6) hnot
  · intro u' u hu' a2 a3 a4 a6 hu b2 b3 b4 b6
    obtain ⟨a, ha⟩ := cellAt_B C hp hD hu' a2 a3 a4 a6
    exact gram5_notRobUni C inj_cW25346 cyc_B ha (cellLe_B C hp hD hu b2 b3 b4 b6) hnot
  · rintro ⟨a, ha⟩ v hv
    exact tailR0_I4_gram C ha hv hnot

end Minimality.TailR0Walls
