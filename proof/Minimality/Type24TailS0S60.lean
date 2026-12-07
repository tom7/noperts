/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailS410

@[expose] public section

/-!
# Type 24 tail certificates for Support 0 (`00`, `02`) and Support 60 (`20`)

Implements the two-triple circuit certificates on `T ∧ H`:
- **Support 0 (`T3 T412 a0 u2 u3`):** `{01234|01v2x23v6-|+n0xe1, 0536|36v2x60v1+|+n2x-n3}`,
  closing note choices `00` (`tailCert_00_of_TH`) and `02` (`tailCert_02_of_TH`).
- **Support 60 (`T70 T92 b0 u1 u3`):** `{01635|01v6x63v2-|+n0x(+n0x-n1), 0234|02v1x23v6+|+n0xe2}`,
  closing note choice `20` (`tailCert_20_of_TH`).

Both use exact polynomial circuit identities (`S0_circuit_id`, `S60_circuit_id`) whose residuals
vanish on the diagonal and have nonpositive off-diagonal entries (`pairG G M ≥ 0` from OB1 `hGo`),
and discharge all `CUT A` (`0 ≤ PhiA Y`) and `CUT B` (`0 ≤ PhiB Y`) literals.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.TailS0S60

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.TailS410

/-! ### 1. Cycles, `ρ`, `σ` for `T3`, `T412`, `T70`, `T92` -/

/-- Cycle `0 → 1 → 2 → 3 → 4` for `T3` (`01234|01v2x23v6-|+n0xe1`). -/
def c3 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem c3_inj : Function.Injective c3 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

def nu3 (Y : Fin 7 → Fin 3 → ℝ) (j : ZMod 5) : Fin 3 → ℝ :=
  cross3 (Y (c3 (j + 1)) - Y (c3 j)) (Y (c3 (j + 2)) - Y (c3 j))

def rho3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(cross3 (cross3 (Y 1 - Y 0) (Y 2 - Y 0)) (cross3 (Y 3 - Y 2) (Y 6 - Y 2)))

def sig3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (nu3 Y 0) ![0, 1, 0]

/-- Cycle `0 → 5 → 3 → 6` for `T412` (`0536|36v2x60v1+|+n2x-n3`). -/
def c412 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

theorem c412_inj : Function.Injective c412 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

def nu412 (Y : Fin 7 → Fin 3 → ℝ) (j : ZMod 4) : Fin 3 → ℝ :=
  cross3 (Y (c412 (j + 1)) - Y (c412 j)) (Y (c412 (j + 2)) - Y (c412 j))

def rho412 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (cross3 (Y 6 - Y 3) (Y 2 - Y 3)) (cross3 (Y 0 - Y 6) (Y 1 - Y 6))

def sig412 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (nu412 Y 2) (-(nu412 Y 3))

/-- Cycle `0 → 1 → 6 → 3 → 5` for `T70` (`01635|01v6x63v2-|+n0x(+n0x-n1)`). -/
def c70 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

theorem c70_inj : Function.Injective c70 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

def nu70 (Y : Fin 7 → Fin 3 → ℝ) (j : ZMod 5) : Fin 3 → ℝ :=
  cross3 (Y (c70 (j + 1)) - Y (c70 j)) (Y (c70 (j + 2)) - Y (c70 j))

def rho70 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(cross3 (cross3 (Y 1 - Y 0) (Y 6 - Y 0)) (cross3 (Y 3 - Y 6) (Y 2 - Y 6)))

def sig70 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (nu70 Y 0) (cross3 (nu70 Y 0) (-(nu70 Y 1)))

/-- Cycle `0 → 2 → 3 → 4` for `T92` (`0234|02v1x23v6+|+n0xe2`), same as `c410`. -/
abbrev c92 : ZMod 4 → Fin 7 := c410

abbrev rho92 : (Fin 7 → Fin 3 → ℝ) → Fin 3 → ℝ := rho410

def sig92 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (nu410 Y 0) ![0, 0, 1]

private theorem det_236_eq (Y : Fin 7 → Fin 3 → ℝ) (w : Fin 7) :
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det =
      (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y w - Y 6]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring

private theorem level0_nonpos_of_not_lexPosL {r : Fin 2 → ℝ} (h : ¬ LexPosL r) : r 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  exact h ⟨0, fun l' hl' => absurd hl' (by simp), hlt⟩

private theorem z3 (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)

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

private theorem zmod5_add1 :
    ((0 : ZMod 5) + 1 = 1) ∧ ((1 : ZMod 5) + 1 = 2) ∧ ((2 : ZMod 5) + 1 = 3) ∧
      ((3 : ZMod 5) + 1 = 4) ∧ ((4 : ZMod 5) + 1 = 0) := by decide

private theorem zmod5_add2 :
    ((0 : ZMod 5) + 2 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧ ((2 : ZMod 5) + 2 = 4) ∧
      ((3 : ZMod 5) + 2 = 0) ∧ ((4 : ZMod 5) + 2 = 1) := by decide

private theorem zc5 (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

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

private theorem c3_eval : (c3 0 = 0) ∧ (c3 1 = 1) ∧ (c3 2 = 2) ∧ (c3 3 = 3) ∧ (c3 4 = 4) := by
  decide

private theorem c412_eval : (c412 0 = 0) ∧ (c412 1 = 5) ∧ (c412 2 = 3) ∧ (c412 3 = 6) := by
  decide

private theorem c70_eval : (c70 0 = 0) ∧ (c70 1 = 1) ∧ (c70 2 = 6) ∧ (c70 3 = 3) ∧ (c70 4 = 5) := by
  decide

private theorem c92_eval : (c92 0 = 0) ∧ (c92 1 = 2) ∧ (c92 2 = 3) ∧ (c92 3 = 4) := by
  decide

private theorem rho3_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0])
    (h2 : Y 2 = ![0, 1, 0]) (h6 : Y 6 = ![0, 0, 1]) :
    rho3 Y = ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    (simp only [rho3, h0, h1, h2, h6, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.neg_apply]; ring)

private theorem sig3_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0]) (h2 : Y 2 = ![0, 1, 0]) :
    sig3 Y = ![1, 0, 0] := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [sig3, nu3, c3, zmod5_add1, zmod5_add2, c3_eval, h0, h1, h2, cross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)

private theorem rho412_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0])
    (h2 : Y 2 = ![0, 1, 0]) (h6 : Y 6 = ![0, 0, 1]) :
    rho412 Y = ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [rho412, h0, h1, h2, h6, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring)

/-- Scalar factor `ds412 = -(d036(5)) = s * (-d046(5)) > 0` for `sig412 Y = ds412 Y • (Y 0 - Y 6)`. -/
def ds412 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, Y 5 - Y 6]).det

private theorem sig412_eq (Y : Fin 7 → Fin 3 → ℝ) :
    sig412 Y = ds412 Y • (Y 0 - Y 6) := by
  have hnu2 : nu412 Y 2 = cross3 (Y 6 - Y 3) (Y 0 - Y 3) := rfl
  have hnu3 : nu412 Y 3 = cross3 (Y 0 - Y 6) (Y 5 - Y 6) := rfl
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    (simp only [sig412, ds412, hnu2, hnu3, cross3, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]; ring)

private theorem rho70_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0])
    (h2 : Y 2 = ![0, 1, 0]) (h6 : Y 6 = ![0, 0, 1]) :
    rho70 Y = ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)] := by
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    (simp only [rho70, h0, h1, h2, h6, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.neg_apply]; ring)

private theorem sig70_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0]) (h6 : Y 6 = ![0, 0, 1]) :
    sig70 Y = ![-Y 3 1, 0, 0] := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [sig70, nu70, c70, zmod5_add1, zmod5_add2, c70_eval, h0, h1, h6, cross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.neg_apply]; ring)

private theorem rho92_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0])
    (h2 : Y 2 = ![0, 1, 0]) (h6 : Y 6 = ![0, 0, 1]) :
    rho92 Y = ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [rho92, rho410, h0, h1, h2, h6, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring)

private theorem sig92_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h2 : Y 2 = ![0, 1, 0]) :
    sig92 Y = ![Y 3 2, -Y 3 2, 0] := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [sig92, nu410, c410, zmod4_add1, zmod4_add2, c92_eval, h0, h2, cross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)

/-! ### 2. Circuit identities `S0_circuit_id` and `S60_circuit_id` -/

/-- Exact circuit identity for Support 0 (`T3 T412 a0 u2 u3`). -/
theorem S0_circuit_id {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : Fin 3) :
    let Y := frameY x 1 0 2 6
    (ds412 Y * (Y 3 1 - 1)) * pivC (rho3 Y) (sig3 Y) a b +
      Y 3 2 * pivC (rho412 Y) (sig412 Y) a b +
      (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * rowL1_note x 1 0 2 6 0 0 a b =
      ds412 Y *
        ![![0, 0, -((Y 3 1 - 1) * Y 3 0) / 2],
          ![0, 0, -((Y 3 1 - 1) * (Y 3 1 + Y 3 2 - 1)) / 2],
          ![-((Y 3 1 - 1) * Y 3 0) / 2, -((Y 3 1 - 1) * (Y 3 1 + Y 3 2 - 1)) / 2, 0]] a b := by
  intro Y
  have hY0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have hY1 : Y 1 = ![0, 0, 0] := frameY_1
  have hY2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have hY6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  change (ds412 Y * (Y 3 1 - 1)) * pivC (rho3 Y) (sig3 Y) a b +
      Y 3 2 * pivC (rho412 Y) (sig412 Y) a b +
      (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * symOuter (Y 0 - Y 6) (Y 3 - Y 2) a b = _
  rw [rho3_eq Y hY0 hY1 hY2 hY6, sig3_eq Y hY0 hY1 hY2,
    rho412_eq Y hY0 hY1 hY2 hY6, sig412_eq Y]
  rcases z3 a with rfl | rfl | rfl <;> rcases z3 b with rfl | rfl | rfl <;>
    (simp only [pivC, symOuter, hY0, hY2, hY6,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- Exact circuit identity for Support 60 (`T70 T92 b0 u1 u3`). -/
theorem S60_circuit_id {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : Fin 3) :
    let Y := frameY x 1 0 2 6
    (Y 3 2 * (Y 3 2 - 1)) * pivC (rho70 Y) (sig70 Y) a b +
      (Y 3 1 ^ 2) * pivC (rho92 Y) (sig92 Y) a b +
      (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * rowL2_note x 1 0 2 6 0 0 a b =
      ![![0, -(Y 3 1 * Y 3 0 * Y 3 2 * (Y 3 2 - 1)) / 2, 0],
        ![-(Y 3 1 * Y 3 0 * Y 3 2 * (Y 3 2 - 1)) / 2, 0,
          -(Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - 1)) / 2],
        ![0, -(Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - 1)) / 2, 0]] a b := by
  intro Y
  have hY0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have hY1 : Y 1 = ![0, 0, 0] := frameY_1
  have hY2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have hY6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  change (Y 3 2 * (Y 3 2 - 1)) * pivC (rho70 Y) (sig70 Y) a b +
      (Y 3 1 ^ 2) * pivC (rho92 Y) (sig92 Y) a b +
      (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * symOuter (Y 2 - Y 0) (Y 6 - Y 3) a b = _
  rw [rho70_eq Y hY0 hY1 hY2 hY6, sig70_eq Y hY0 hY1 hY6,
    rho92_eq Y hY0 hY1 hY2 hY6, sig92_eq Y hY0 hY2]
  rcases z3 a with rfl | rfl | rfl <;> rcases z3 b with rfl | rfl | rfl <;>
    (simp only [pivC, symOuter, hY0, hY2, hY6,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.sub_apply]; ring)

/-! ### 3. `CUT B` from `0 ≤ PhiB Y` and `PivValid` on `T ∧ H` -/

/-- All 4 `CUT B` `ρ`-literals (`r05v3, r05v4, r53v0, r53v4` for `rho412 = 016 ∧ 236`) follow from
`0 ≤ PhiB Y` (`H`). -/
theorem cutB_of_PhiB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s : ℝ} (hs : 0 < s) {t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    0 ≤ (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rho412 Y]).det ∧
    0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho412 Y]).det ∧
    0 ≤ (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, rho412 Y]).det ∧
    0 ≤ (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, rho412 Y]).det := by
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
  have id1 : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rho412 Y]).det = s * PhiB Y := by
    rw [rho412_eq Y Y0 Y1 Y2 Y6]
    dsimp only [PhiB]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, h3c]
    rw [Y0, Y1, Y2, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have id2 : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho412 Y]).det = PhiB Y := by
    rw [rho412_eq Y Y0 Y1 Y2 Y6]
    dsimp only [PhiB]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, h3c]
    rw [Y0, Y1, Y2, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have id3 : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, rho412 Y]).det = s * PhiB Y := by
    rw [rho412_eq Y Y0 Y1 Y2 Y6]
    dsimp only [PhiB]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, h3c]
    rw [Y0, Y1, Y2, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have id4 : (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, rho412 Y]).det = (s + t - 1) * PhiB Y := by
    rw [rho412_eq Y Y0 Y1 Y2 Y6]
    dsimp only [PhiB]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, h3c]
    rw [Y0, Y1, Y2, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [id1]; exact mul_nonneg hs.le hPhiB
  · rw [id2]; exact hPhiB
  · rw [id3]; exact mul_nonneg hs.le hPhiB
  · rw [id4]; exact mul_nonneg hst1.le hPhiB

/-- Remaining open `SAMP` + strict `(q0, s0)` literals for **Support 0** (`T3` and `T412`) on `T ∧ H`:
- `T3`: `r34v1`, `r40v6`, `g2(234)`, and strict `(q0_3, s0_3)`.
- `T412`: `r05v2`, `r53v1`, and strict `(q0_412, s0_412)`. -/
def S0Open (Y : Fin 7 → Fin 3 → ℝ) (q0_3 s0_3 q0_412 s0_412 : Fin 3 → ℝ) : Prop :=
  0 ≤ (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho3 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho3 Y]).det ∧
  0 ≤ RimCell.omega (sig3 Y) (Y 3 - Y 2) (Y 4 - Y 2) ∧
  (∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c3 i → w ≠ c3 (i + 1) →
    0 < (Matrix.of ![Y (c3 (i + 1)) - Y (c3 i), Y w - Y (c3 i), q0_3]).det) ∧
  (∀ i : ZMod 5, 0 < RimCell.omega s0_3 (Y (c3 (i + 1)) - Y (c3 i))
    (Y (c3 (i + 2)) - Y (c3 i))) ∧
  0 ≤ (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rho412 Y]).det ∧
  0 ≤ (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, rho412 Y]).det ∧
  (∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c412 i → w ≠ c412 (i + 1) →
    0 < (Matrix.of ![Y (c412 (i + 1)) - Y (c412 i), Y w - Y (c412 i), q0_412]).det) ∧
  (∀ i : ZMod 4, 0 < RimCell.omega s0_412 (Y (c412 (i + 1)) - Y (c412 i))
    (Y (c412 (i + 2)) - Y (c412 i)))

private theorem T3_rho_sig_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (hr34v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3, rho3 (frameY x 1 0 2 6)]).det)
    (hr40v6 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4, rho3 (frameY x 1 0 2 6)]).det)
    (hg2 : 0 ≤ RimCell.omega (sig3 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2)) :
    (∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c3 i → w ≠ c3 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (c3 (i + 1)) - frameY x 1 0 2 6 (c3 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (c3 i), rho3 (frameY x 1 0 2 6)]).det) ∧
    (∀ i : ZMod 5, 0 ≤ RimCell.omega (sig3 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (c3 (i + 1)) - frameY x 1 0 2 6 (c3 i))
      (frameY x 1 0 2 6 (c3 (i + 2)) - frameY x 1 0 2 6 (c3 i))) := by
  let Y := frameY x 1 0 2 6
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
  have hrho_eq : rho3 Y = rho410 Y := by
    rw [rho3_eq Y Y0 Y1 Y2 Y6]
    ext c; rcases z3 c with rfl | rfl | rfl <;>
      (simp only [rho410, Y0, Y1, Y2, Y6, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring)
  have hr01 : ∀ w : Fin 7, 0 ≤ Y w 2 →
      0 ≤ (Matrix.of ![Y 1 - Y 0, Y w - Y 0, rho3 Y]).det := fun w hw => by
    rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  have hr12 : ∀ w : Fin 7, 0 ≤ Y w 2 →
      0 ≤ (Matrix.of ![Y 2 - Y 1, Y w - Y 1, rho3 Y]).det := fun w hw => by
    rw [rho3_eq Y Y0 Y1 Y2 Y6, Y1, Y2]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  have hr23 : ∀ w : Fin 7, 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det →
      0 ≤ (Matrix.of ![Y 3 - Y 2, Y w - Y 2, rho3 Y]).det := fun w hw => by
    rw [rho3_eq Y Y0 Y1 Y2 Y6]
    have hid : (Matrix.of ![Y 3 - Y 2, Y w - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hw
  refine ⟨?_, ?_⟩
  · intro i w hw0 hw1
    change 0 ≤ (Matrix.of ![Y (c3 (i + 1)) - Y (c3 i), Y w - Y (c3 i), rho3 Y]).det
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1, c3_eval] at hw0 hw1 ⊢ <;>
      rcases zw7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y2]; simp [Matrix.det_fin_three]
    · exact hr01 3 (by linarith)
    · exact hr01 4 hc4.le
    · exact hr01 5 hc5.le
    · exact hr01 6 (by rw [Y6]; simp)
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y2]; simp [Matrix.det_fin_three]
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact hr12 3 (by linarith)
    · exact hr12 4 hc4.le
    · exact hr12 5 hc5.le
    · exact hr12 6 (by rw [Y6]; simp)
    · exact hr23 0 (det_236_eq Y 0 ▸ (det_236_w_pos F 0 (by decide)).le)
    · exact hr23 1 (det_236_eq Y 1 ▸ (det_236_w_pos F 1 (by decide)).le)
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact hr23 4 hd236_4.le
    · exact hr23 5 hd236_5.le
    · exact hr23 6 (by simp [Matrix.det_fin_three]; ring_nf; exact le_rfl)
    · rw [hrho_eq]; exact hcA.1
    · exact hr34v1
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y2]
      have hid : (Matrix.of ![Y 4 - Y 3, ![0, 1, 0] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
          Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · rw [hrho_eq]; exact hcA.2.1
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y6]
      have hid : (Matrix.of ![Y 4 - Y 3, ![0, 0, 1] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
          (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
    · exact absurd rfl hw1
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
    · rw [hrho_eq]; exact hcA.2.2.1
    · exact absurd rfl hw0
    · rw [hrho_eq]; exact hcA.2.2.2
    · exact hr40v6
  · intro i
    change 0 ≤ RimCell.omega (sig3 Y) (Y (c3 (i + 1)) - Y (c3 i)) (Y (c3 (i + 2)) - Y (c3 i))
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1, zmod5_add2, c3_eval]
    · -- g0(012) = 0
      rw [sig3_eq Y Y0 Y1 Y2, Y0, Y1, Y2]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
    · -- g1(123) = c3 > 0
      rw [sig3_eq Y Y0 Y1 Y2, Y1, Y2]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
    · exact hg2
    · -- g3(340) = t * d0345(1) > 0
      rw [sig3_eq Y Y0 Y1 Y2]
      have hd1 := d0345_pos F 1 (Or.inl rfl)
      have hid : RimCell.omega ![1, 0, 0] (Y 4 - Y 3) (Y 0 - Y 3) =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]
        rw [Y0, Y1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hid]; exact mul_nonneg ht.le hd1.le
    · -- g4(401) = 0
      rw [sig3_eq Y Y0 Y1 Y2, Y0, Y1]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl

theorem pivValid_T3_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (q0_3 s0_3 q0_412 s0_412 : Fin 3 → ℝ)
    (hopen : S0Open (frameY x 1 0 2 6) q0_3 s0_3 q0_412 s0_412) :
    PivValid (frameY x 1 0 2 6) c3 (rho3 (frameY x 1 0 2 6)) (sig3 (frameY x 1 0 2 6)) q0_3 s0_3 := by
  obtain ⟨hr34v1, hr40v6, hg2, hq0, hs0, _⟩ := hopen
  have h := T3_rho_sig_nonneg F hC ht hx3 hg5 hPhiA hr34v1 hr40v6 hg2
  exact ⟨h.1, hq0, h.2, hs0⟩

private theorem T412_rho_sig_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hr05v2 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0, rho412 (frameY x 1 0 2 6)]).det)
    (hr53v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 5, rho412 (frameY x 1 0 2 6)]).det) :
    (∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c412 i → w ≠ c412 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (c412 (i + 1)) - frameY x 1 0 2 6 (c412 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (c412 i), rho412 (frameY x 1 0 2 6)]).det) ∧
    (∀ i : ZMod 4, 0 ≤ RimCell.omega (sig412 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (c412 (i + 1)) - frameY x 1 0 2 6 (c412 i))
      (frameY x 1 0 2 6 (c412 (i + 2)) - frameY x 1 0 2 6 (c412 i))) := by
  let Y := frameY x 1 0 2 6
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
  have hb3 : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa [Y] using hc.symm ▸ this
  have hbc3 : 1 < Y 3 1 + Y 3 2 := by
    have hc3 : 0 < Y 3 2 := coord_pos_0 F 3 (Or.inl rfl)
    linarith
  have hcB := cutB_of_PhiB F hs hx3 hPhiB
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hb5 : 0 < Y 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det :=
    det_236_eq Y 4 ▸ det_236_w_pos F 4 (by decide)
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
    det_236_eq Y 5 ▸ det_236_w_pos F 5 (by decide)
  have hr36 : ∀ w : Fin 7, 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det →
      0 ≤ (Matrix.of ![Y 6 - Y 3, Y w - Y 3, rho412 Y]).det := fun w hw => by
    rw [rho412_eq Y Y0 Y1 Y2 Y6]
    have hid : (Matrix.of ![Y 6 - Y 3, Y w - Y 3, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
        Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hw
  have hr60 : ∀ w : Fin 7, 0 ≤ Y w 1 →
      0 ≤ (Matrix.of ![Y 0 - Y 6, Y w - Y 6, rho412 Y]).det := fun w hw => by
    rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  refine ⟨?_, ?_⟩
  · intro i w hw0 hw1
    change 0 ≤ (Matrix.of ![Y (c412 (i + 1)) - Y (c412 i), Y w - Y (c412 i), rho412 Y]).det
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      simp only [zmod4_add1, c412_eval] at hw0 hw1 ⊢ <;>
      rcases zw7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw0
    · rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
    · exact hr05v2
    · exact hcB.1
    · exact hcB.2.1
    · exact absurd rfl hw1
    · rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
    · exact hcB.2.2.1
    · exact hr53v1
    · rw [rho412_eq Y Y0 Y1 Y2 Y6, Y2]
      have hid : (Matrix.of ![Y 3 - Y 5, ![0, 1, 0] - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
          (Y 3 1 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_5.le
    · exact absurd rfl hw1
    · exact hcB.2.2.2
    · exact absurd rfl hw0
    · rw [rho412_eq Y Y0 Y1 Y2 Y6, Y6]
      have hid : (Matrix.of ![Y 3 - Y 5, ![0, 0, 1] - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
          Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_5.le
    · exact hr36 0 (det_236_eq Y 0 ▸ (det_236_w_pos F 0 (by decide)).le)
    · exact hr36 1 (det_236_eq Y 1 ▸ (det_236_w_pos F 1 (by decide)).le)
    · exact hr36 2 (by simp [Matrix.det_fin_three])
    · exact absurd rfl hw0
    · exact hr36 4 hd236_4.le
    · exact hr36 5 hd236_5.le
    · exact absurd rfl hw1
    · exact absurd rfl hw1
    · rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; rfl
    · exact hr60 2 (by rw [Y2]; simp)
    · exact hr60 3 (by linarith)
    · exact hr60 4 hb4.le
    · exact hr60 5 hb5.le
    · exact absurd rfl hw0
  · intro i
    change 0 ≤ RimCell.omega (sig412 Y) (Y (c412 (i + 1)) - Y (c412 i))
      (Y (c412 (i + 2)) - Y (c412 i))
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      simp only [zmod4_add1, zmod4_add2, c412_eval]
    · -- g0(053) = s^2 * d0345(6)^2 >= 0
      have hid : RimCell.omega (sig412 Y) (Y 5 - Y 0) (Y 3 - Y 0) =
          s ^ 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ^ 2 := by
        rw [sig412_eq Y]
        simp only [RimCell.omega, ds412, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, h3c]
        rw [Y0, Y6]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hid]; positivity
    · -- g1(536) = s^2 * d0345(6)^2 >= 0
      have hid : RimCell.omega (sig412 Y) (Y 3 - Y 5) (Y 6 - Y 5) =
          s ^ 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ^ 2 := by
        rw [sig412_eq Y]
        simp only [RimCell.omega, ds412, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, h3c]
        rw [Y0, Y6]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hid]; positivity
    · -- g2(360) = 0
      rw [sig412_eq Y, Y0, Y6]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf; exact le_rfl
    · -- g3(605) = 0
      rw [sig412_eq Y, Y0, Y6]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf; exact le_rfl

theorem pivValid_T412_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (q0_3 s0_3 q0_412 s0_412 : Fin 3 → ℝ)
    (hopen : S0Open (frameY x 1 0 2 6) q0_3 s0_3 q0_412 s0_412) :
    PivValid (frameY x 1 0 2 6) c412 (rho412 (frameY x 1 0 2 6))
      (sig412 (frameY x 1 0 2 6)) q0_412 s0_412 := by
  obtain ⟨_, _, _, _, _, hr05v2, hr53v1, hq0, hs0⟩ := hopen
  have h := T412_rho_sig_nonneg F hC hs hx3 hg1 hPhiB hr05v2 hr53v1
  exact ⟨h.1, hq0, h.2, hs0⟩

private theorem ds412_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ds412 (frameY x 1 0 2 6) := by
  let Y := frameY x 1 0 2 6
  change 0 < ds412 Y
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    linarith
  have hd : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det < 0 := d046_neg F 5 (by decide)
  have hid : ds412 Y = s * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) := by
    simp only [ds412, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
  rw [hid]; exact mul_pos hs (by linarith)

private theorem pairG_S0_disj {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (ha0 : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) < 0) :
    0 < pairG (frameGram x 1 0 2 6) (pivC (rho3 (frameY x 1 0 2 6)) (sig3 (frameY x 1 0 2 6))) ∨
    0 < pairG (frameGram x 1 0 2 6) (pivC (rho412 (frameY x 1 0 2 6)) (sig412 (frameY x 1 0 2 6))) := by
  let Y := frameY x 1 0 2 6
  have hE := frameE_det_ne_of_fac F
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hc3 : 0 < Y 3 2 := coord_pos_0 F 3 (Or.inl rfl)
  have hb3 : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa [Y] using hc.symm ▸ this
  have hbc3 : 0 < Y 3 1 + Y 3 2 - 1 := by linarith
  have hds := ds412_pos F hs hx3
  have hsum : (ds412 Y * (Y 3 1 - 1)) * pairG (frameGram x 1 0 2 6) (pivC (rho3 Y) (sig3 Y)) +
      Y 3 2 * pairG (frameGram x 1 0 2 6) (pivC (rho412 Y) (sig412 Y)) +
      (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) =
      ds412 Y * (
        (-((Y 3 1 - 1) * Y 3 0)) * frameGram x 1 0 2 6 0 2 +
        (-((Y 3 1 - 1) * (Y 3 1 + Y 3 2 - 1))) * frameGram x 1 0 2 6 1 2) := by
    have hsym := frameGram_symm x 1 0 2 6
    simp only [pairG, Fin.sum_univ_three]
    have e00 : (ds412 Y * (Y 3 1 - 1)) * pivC (rho3 Y) (sig3 Y) 0 0 +
        Y 3 2 * pivC (rho412 Y) (sig412 Y) 0 0 +
        (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * rowL1_note x 1 0 2 6 0 0 0 0 = 0 := by
      simpa [Y] using S0_circuit_id hE 0 0
    have e01 : (ds412 Y * (Y 3 1 - 1)) * pivC (rho3 Y) (sig3 Y) 0 1 +
        Y 3 2 * pivC (rho412 Y) (sig412 Y) 0 1 +
        (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * rowL1_note x 1 0 2 6 0 0 0 1 = 0 := by
      simpa [Y] using S0_circuit_id hE 0 1
    have e02 : (ds412 Y * (Y 3 1 - 1)) * pivC (rho3 Y) (sig3 Y) 0 2 +
        Y 3 2 * pivC (rho412 Y) (sig412 Y) 0 2 +
        (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * rowL1_note x 1 0 2 6 0 0 0 2 =
        ds412 Y * (-((Y 3 1 - 1) * Y 3 0) / 2) := by
      simpa [Y] using S0_circuit_id hE 0 2
    have e10 : (ds412 Y * (Y 3 1 - 1)) * pivC (rho3 Y) (sig3 Y) 1 0 +
        Y 3 2 * pivC (rho412 Y) (sig412 Y) 1 0 +
        (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * rowL1_note x 1 0 2 6 0 0 1 0 = 0 := by
      simpa [Y] using S0_circuit_id hE 1 0
    have e11 : (ds412 Y * (Y 3 1 - 1)) * pivC (rho3 Y) (sig3 Y) 1 1 +
        Y 3 2 * pivC (rho412 Y) (sig412 Y) 1 1 +
        (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * rowL1_note x 1 0 2 6 0 0 1 1 = 0 := by
      simpa [Y] using S0_circuit_id hE 1 1
    have e12 : (ds412 Y * (Y 3 1 - 1)) * pivC (rho3 Y) (sig3 Y) 1 2 +
        Y 3 2 * pivC (rho412 Y) (sig412 Y) 1 2 +
        (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * rowL1_note x 1 0 2 6 0 0 1 2 =
        ds412 Y * (-((Y 3 1 - 1) * (Y 3 1 + Y 3 2 - 1)) / 2) := by
      simpa [Y] using S0_circuit_id hE 1 2
    have e20 : (ds412 Y * (Y 3 1 - 1)) * pivC (rho3 Y) (sig3 Y) 2 0 +
        Y 3 2 * pivC (rho412 Y) (sig412 Y) 2 0 +
        (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * rowL1_note x 1 0 2 6 0 0 2 0 =
        ds412 Y * (-((Y 3 1 - 1) * Y 3 0) / 2) := by
      simpa [Y] using S0_circuit_id hE 2 0
    have e21 : (ds412 Y * (Y 3 1 - 1)) * pivC (rho3 Y) (sig3 Y) 2 1 +
        Y 3 2 * pivC (rho412 Y) (sig412 Y) 2 1 +
        (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * rowL1_note x 1 0 2 6 0 0 2 1 =
        ds412 Y * (-((Y 3 1 - 1) * (Y 3 1 + Y 3 2 - 1)) / 2) := by
      simpa [Y] using S0_circuit_id hE 2 1
    have e22 : (ds412 Y * (Y 3 1 - 1)) * pivC (rho3 Y) (sig3 Y) 2 2 +
        Y 3 2 * pivC (rho412 Y) (sig412 Y) 2 2 +
        (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * rowL1_note x 1 0 2 6 0 0 2 2 = 0 := by
      simpa [Y] using S0_circuit_id hE 2 2
    have hG02 : frameGram x 1 0 2 6 2 0 = frameGram x 1 0 2 6 0 2 := hsym 2 0
    have hG12 : frameGram x 1 0 2 6 2 1 = frameGram x 1 0 2 6 1 2 := hsym 2 1
    linear_combination frameGram x 1 0 2 6 0 0 * e00 + frameGram x 1 0 2 6 0 1 * e01 +
      frameGram x 1 0 2 6 0 2 * e02 + frameGram x 1 0 2 6 1 0 * e10 +
      frameGram x 1 0 2 6 1 1 * e11 + frameGram x 1 0 2 6 1 2 * e12 +
      frameGram x 1 0 2 6 2 0 * e20 + frameGram x 1 0 2 6 2 1 * e21 +
      frameGram x 1 0 2 6 2 2 * e22 -
      ds412 Y * ((Y 3 1 - 1) * Y 3 0 / 2) * hG02 -
      ds412 Y * ((Y 3 1 - 1) * (Y 3 1 + Y 3 2 - 1) / 2) * hG12
  have hG02 : frameGram x 1 0 2 6 0 2 ≤ 0 := hGo 0 2 (by decide)
  have hG12 : frameGram x 1 0 2 6 1 2 ≤ 0 := hGo 1 2 (by decide)
  have hrhs : 0 ≤ ds412 Y * (
      (-((Y 3 1 - 1) * Y 3 0)) * frameGram x 1 0 2 6 0 2 +
      (-((Y 3 1 - 1) * (Y 3 1 + Y 3 2 - 1))) * frameGram x 1 0 2 6 1 2) := by
    have t1 : 0 ≤ (-((Y 3 1 - 1) * Y 3 0)) * frameGram x 1 0 2 6 0 2 :=
      mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hG02
    have t2 : 0 ≤ (-((Y 3 1 - 1) * (Y 3 1 + Y 3 2 - 1))) * frameGram x 1 0 2 6 1 2 :=
      mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hG12
    exact mul_nonneg hds.le (add_nonneg t1 t2)
  have ha0_term : (ds412 Y * (Y 3 1 + Y 3 2 - 1)) * pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hds hbc3) ha0
  have hpos_sum : 0 < (ds412 Y * (Y 3 1 - 1)) * pairG (frameGram x 1 0 2 6) (pivC (rho3 Y) (sig3 Y)) +
      Y 3 2 * pairG (frameGram x 1 0 2 6) (pivC (rho412 Y) (sig412 Y)) := by linarith
  by_contra hnone
  push Not at hnone
  have h1 : (ds412 Y * (Y 3 1 - 1)) * pairG (frameGram x 1 0 2 6) (pivC (rho3 Y) (sig3 Y)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hds (by linarith)).le hnone.1
  have h2 : Y 3 2 * pairG (frameGram x 1 0 2 6) (pivC (rho412 Y) (sig412 Y)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc3.le hnone.2
  linarith

private theorem tailCert_0j_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (q0_3 s0_3 q0_412 s0_412 : Fin 3 → ℝ)
    (hopen : S0Open (frameY x 1 0 2 6) q0_3 s0_3 q0_412 s0_412)
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) = 0 →
      IsRupert (univ.image x))
    (j : Fin 4) : TailCert x 0 j := by
  intro hE hGo _ _ hfail1 _
  have ha0_le : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL hfail1
  rcases lt_or_eq_of_le ha0_le with ha0_lt | ha0_eq
  · rcases pairG_S0_disj F hC hs hx3 hg1 hGo ha0_lt with hp3 | hp412
    · have hpiv := pivValid_T3_of_TH F hC ht hx3 hg5 hPhiA q0_3 s0_3 q0_412 s0_412 hopen
      exact pivLeaf_poly x 1 0 2 6 hE (EdgeViewLink.inj_of_fac24 F) (k := 5) (by norm_num)
        c3 c3_inj (rho3 (frameY x 1 0 2 6)) (sig3 (frameY x 1 0 2 6)) q0_3 s0_3
        hpiv.1 hpiv.2.1 hpiv.2.2.1 hpiv.2.2.2 hp3
    · have hpiv := pivValid_T412_of_TH F hC hs hx3 hg1 hPhiB q0_3 s0_3 q0_412 s0_412 hopen
      exact pivLeaf_poly x 1 0 2 6 hE (EdgeViewLink.inj_of_fac24 F) (k := 4) (by norm_num)
        c412 c412_inj (rho412 (frameY x 1 0 2 6)) (sig412 (frameY x 1 0 2 6)) q0_412 s0_412
        hpiv.1 hpiv.2.1 hpiv.2.2.1 hpiv.2.2.2 hp412
  · exact htie ha0_eq

/-- **Corollary `tailCert_00_of_TH`:** discharges `TailCert x 0 0` (note choice `00`) on `T ∧ H`
via Support 0 (`T3 T412 a0 u2 u3`). -/
theorem tailCert_00_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (q0_3 s0_3 q0_412 s0_412 : Fin 3 → ℝ)
    (hopen : S0Open (frameY x 1 0 2 6) q0_3 s0_3 q0_412 s0_412)
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 0 0 :=
  tailCert_0j_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB q0_3 s0_3 q0_412 s0_412 hopen htie 0

/-- **Corollary `tailCert_02_of_TH`:** discharges `TailCert x 0 2` (note choice `02`) on `T ∧ H`
via Support 0 (`T3 T412 a0 u2 u3`, no extra hypothesis beyond `S0Open` and `htie`). -/
theorem tailCert_02_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (q0_3 s0_3 q0_412 s0_412 : Fin 3 → ℝ)
    (hopen : S0Open (frameY x 1 0 2 6) q0_3 s0_3 q0_412 s0_412)
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 0 2 :=
  tailCert_0j_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB q0_3 s0_3 q0_412 s0_412 hopen htie 2

/-! ### 4. Support 60 (`T70 T92 b0 u1 u3`, choice `20`) -/

/-- Remaining open `SAMP` + strict `(q0, s0)` literals for **Support 60** (`T70` and `T92`) on `T ∧ H`:
- `T70`: `r35v1`, `r50v2`, the 5 Gram `σ`-literals `g0..g4`, and strict `(q0_70, s0_70)`.
- `T92`: `r34v1`, `r40v6`, and strict `(q0_92, s0_92)`. -/
def S60Open (Y : Fin 7 → Fin 3 → ℝ) (q0_70 s0_70 q0_92 s0_92 : Fin 3 → ℝ) : Prop :=
  0 ≤ (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rho70 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, rho70 Y]).det ∧
  (∀ i : ZMod 5, 0 ≤ RimCell.omega (sig70 Y) (Y (c70 (i + 1)) - Y (c70 i))
    (Y (c70 (i + 2)) - Y (c70 i))) ∧
  (∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c70 i → w ≠ c70 (i + 1) →
    0 < (Matrix.of ![Y (c70 (i + 1)) - Y (c70 i), Y w - Y (c70 i), q0_70]).det) ∧
  (∀ i : ZMod 5, 0 < RimCell.omega s0_70 (Y (c70 (i + 1)) - Y (c70 i))
    (Y (c70 (i + 2)) - Y (c70 i))) ∧
  0 ≤ (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho92 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho92 Y]).det ∧
  (∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c92 i → w ≠ c92 (i + 1) →
    0 < (Matrix.of ![Y (c92 (i + 1)) - Y (c92 i), Y w - Y (c92 i), q0_92]).det) ∧
  (∀ i : ZMod 4, 0 < RimCell.omega s0_92 (Y (c92 (i + 1)) - Y (c92 i))
    (Y (c92 (i + 2)) - Y (c92 i)))

private theorem T70_rho_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hr35v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3, rho70 (frameY x 1 0 2 6)]).det)
    (hr50v2 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5, rho70 (frameY x 1 0 2 6)]).det) :
    ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c70 i → w ≠ c70 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (c70 (i + 1)) - frameY x 1 0 2 6 (c70 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (c70 i), rho70 (frameY x 1 0 2 6)]).det := by
  let Y := frameY x 1 0 2 6
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hb3 : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa [Y] using hc.symm ▸ this
  have hbc3 : 1 < Y 3 1 + Y 3 2 := by
    have hc3 : 0 < Y 3 2 := coord_pos_0 F 3 (Or.inl rfl)
    linarith
  have hcB := cutB_of_PhiB F hs hx3 hPhiB
  have hrho_eq : rho70 Y = -rho412 Y := by
    rw [rho70_eq Y Y0 Y1 Y2 Y6, rho412_eq Y Y0 Y1 Y2 Y6]
    ext c; rcases z3 c with rfl | rfl | rfl <;> simp
  have hneg_det : ∀ a b : Fin 3 → ℝ,
      (Matrix.of ![a, b, -rho412 Y]).det = (Matrix.of ![b, a, rho412 Y]).det := fun a b => by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.neg_apply]; ring
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hb5 : 0 < Y 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det :=
    det_236_eq Y 4 ▸ det_236_w_pos F 4 (by decide)
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
    det_236_eq Y 5 ▸ det_236_w_pos F 5 (by decide)
  have hr01 : ∀ w : Fin 7, 0 ≤ Y w 1 →
      0 ≤ (Matrix.of ![Y 1 - Y 0, Y w - Y 0, rho70 Y]).det := fun w hw => by
    rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  have hr16 : ∀ w : Fin 7, 0 ≤ Y w 1 →
      0 ≤ (Matrix.of ![Y 6 - Y 1, Y w - Y 1, rho70 Y]).det := fun w hw => by
    rw [rho70_eq Y Y0 Y1 Y2 Y6, Y1, Y6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  have hr63 : ∀ w : Fin 7, 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det →
      0 ≤ (Matrix.of ![Y 3 - Y 6, Y w - Y 6, rho70 Y]).det := fun w hw => by
    rw [rho70_eq Y Y0 Y1 Y2 Y6]
    have hid : (Matrix.of ![Y 3 - Y 6, Y w - Y 6, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
        Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hw
  intro i w hw0 hw1
  change 0 ≤ (Matrix.of ![Y (c70 (i + 1)) - Y (c70 i), Y w - Y (c70 i), rho70 Y]).det
  rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [zmod5_add1, c70_eval] at hw0 hw1 ⊢ <;>
    rcases zw7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hw0
  · exact absurd rfl hw1
  · exact hr01 2 (by rw [Y2]; simp)
  · exact hr01 3 (by linarith)
  · exact hr01 4 hb4.le
  · exact hr01 5 hb5.le
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y6]; simp [Matrix.det_fin_three]
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y6]; simp [Matrix.det_fin_three]
  · exact absurd rfl hw0
  · exact hr16 2 (by rw [Y2]; simp)
  · exact hr16 3 (by linarith)
  · exact hr16 4 hb4.le
  · exact hr16 5 hb5.le
  · exact absurd rfl hw1
  · exact hr63 0 (det_236_eq Y 0 ▸ (det_236_w_pos F 0 (by decide)).le)
  · exact hr63 1 (det_236_eq Y 1 ▸ (det_236_w_pos F 1 (by decide)).le)
  · exact hr63 2 (by simp [Matrix.det_fin_three])
  · exact absurd rfl hw1
  · exact hr63 4 hd236_4.le
  · exact hr63 5 hd236_5.le
  · exact absurd rfl hw0
  · rw [hrho_eq, hneg_det]
    have hdet : (Matrix.of ![Y 0 - Y 3, Y 5 - Y 3, rho412 Y]).det =
        (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hdet]; exact hcB.1
  · exact hr35v1
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y2]
    have hid : (Matrix.of ![Y 5 - Y 3, ![0, 1, 0] - Y 3, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
        (Y 3 1 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hd236_5.le
  · exact absurd rfl hw0
  · rw [hrho_eq, hneg_det]
    have hdet : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, rho412 Y]).det =
        (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hdet]; exact hcB.2.2.2
  · exact absurd rfl hw1
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y6]
    have hid : (Matrix.of ![Y 5 - Y 3, ![0, 0, 1] - Y 3, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
        Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hd236_5.le
  · exact absurd rfl hw1
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  · exact hr50v2
  · rw [hrho_eq, hneg_det]
    have hdet : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, rho412 Y]).det =
        (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hdet]; exact hcB.1
  · rw [hrho_eq, hneg_det]
    have hdet : (Matrix.of ![Y 4 - Y 5, Y 0 - Y 5, rho412 Y]).det =
        (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hdet]; exact hcB.2.1
  · exact absurd rfl hw0
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith

theorem pivValid_T70_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (q0_70 s0_70 q0_92 s0_92 : Fin 3 → ℝ)
    (hopen : S60Open (frameY x 1 0 2 6) q0_70 s0_70 q0_92 s0_92) :
    PivValid (frameY x 1 0 2 6) c70 (rho70 (frameY x 1 0 2 6))
      (sig70 (frameY x 1 0 2 6)) q0_70 s0_70 := by
  obtain ⟨hr35v1, hr50v2, hsig, hq0, hs0, _⟩ := hopen
  exact ⟨T70_rho_nonneg F hC hs hx3 hg1 hPhiB hr35v1 hr50v2, hq0, hsig, hs0⟩

private theorem T92_rho_sig_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (hr34v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3, rho92 (frameY x 1 0 2 6)]).det)
    (hr40v6 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4, rho92 (frameY x 1 0 2 6)]).det) :
    (∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c92 i → w ≠ c92 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (c92 (i + 1)) - frameY x 1 0 2 6 (c92 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (c92 i), rho92 (frameY x 1 0 2 6)]).det) ∧
    (∀ i : ZMod 4, 0 ≤ RimCell.omega (sig92 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (c92 (i + 1)) - frameY x 1 0 2 6 (c92 i))
      (frameY x 1 0 2 6 (c92 (i + 2)) - frameY x 1 0 2 6 (c92 i))) := by
  let Y := frameY x 1 0 2 6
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
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have hbc3 : 1 < Y 3 1 + Y 3 2 := by
    have hb3 : 0 < Y 3 1 := coord_pos_1 F 3 (Or.inl rfl)
    linarith
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hc4 : 0 < Y 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det :=
    det_236_eq Y 4 ▸ det_236_w_pos F 4 (by decide)
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
    det_236_eq Y 5 ▸ det_236_w_pos F 5 (by decide)
  have hcA := cutA_of_PhiA F ht hx3 hPhiA
  have hd2 := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hrho92_eq : rho92 Y = ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
    ext c; rcases z3 c with rfl | rfl | rfl <;>
      (simp only [rho92, rho410, Y0, Y1, Y2, Y6, cross3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)
  have hr02 : ∀ w : Fin 7, 0 ≤ Y w 2 →
      0 ≤ (Matrix.of ![Y 2 - Y 0, Y w - Y 0, rho92 Y]).det := fun w hw => by
    rw [hrho92_eq, Y0, Y2]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  have hr23 : ∀ w : Fin 7, 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det →
      0 ≤ (Matrix.of ![Y 3 - Y 2, Y w - Y 2, rho92 Y]).det := fun w hw => by
    rw [hrho92_eq]
    have hid : (Matrix.of ![Y 3 - Y 2, Y w - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hw
  refine ⟨?_, ?_⟩
  · intro i w hw0 hw1
    change 0 ≤ (Matrix.of ![Y (c92 (i + 1)) - Y (c92 i), Y w - Y (c92 i), rho92 Y]).det
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      simp only [zmod4_add1, c92_eval] at hw0 hw1 ⊢ <;>
      rcases zw7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw0
    · rw [hrho92_eq, Y0, Y1, Y2]; simp [Matrix.det_fin_three]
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
    · rw [hrho92_eq, Y2]
      have hid : (Matrix.of ![Y 4 - Y 3, ![0, 1, 0] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
          Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact hcA.2.1
    · rw [hrho92_eq, Y6]
      have hid : (Matrix.of ![Y 4 - Y 3, ![0, 0, 1] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
          (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
    · exact absurd rfl hw1
    · rw [hrho92_eq, Y0, Y1]; simp only [Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
    · rw [hrho92_eq, Y0, Y2]; simp only [Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
    · exact hcA.2.2.1
    · exact absurd rfl hw0
    · exact hcA.2.2.2
    · exact hr40v6
  intro i
  change 0 ≤ RimCell.omega (sig92 Y) (Y (c92 (i + 1)) - Y (c92 i))
    (Y (c92 (i + 2)) - Y (c92 i))
  rcases zc4 i with rfl | rfl | rfl | rfl <;>
    simp only [zmod4_add1, zmod4_add2, c92_eval]
  · -- g0(023) = 0
    rw [sig92_eq Y Y0 Y2, Y0, Y2]
    simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
  · -- g1(234) = c3 * t * d0345(2) > 0
    rw [sig92_eq Y Y0 Y2]
    have hid : RimCell.omega ![Y 3 2, -Y 3 2, 0] (Y 3 - Y 2) (Y 4 - Y 2) =
        Y 3 2 * t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]
      rw [Y0, Y2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hid]; exact mul_nonneg (mul_nonneg (by linarith) ht.le) hd2.le
  · -- g2(340) = c3 * t * d0345(2) > 0
    rw [sig92_eq Y Y0 Y2]
    have hid : RimCell.omega ![Y 3 2, -Y 3 2, 0] (Y 4 - Y 3) (Y 0 - Y 3) =
        Y 3 2 * t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]
      rw [Y0, Y2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hid]; exact mul_nonneg (mul_nonneg (by linarith) ht.le) hd2.le
  · -- g3(402) = 0
    rw [sig92_eq Y Y0 Y2, Y0, Y2]
    simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl

theorem pivValid_T92_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (q0_70 s0_70 q0_92 s0_92 : Fin 3 → ℝ)
    (hopen : S60Open (frameY x 1 0 2 6) q0_70 s0_70 q0_92 s0_92) :
    PivValid (frameY x 1 0 2 6) c92 (rho92 (frameY x 1 0 2 6))
      (sig92 (frameY x 1 0 2 6)) q0_92 s0_92 := by
  obtain ⟨_, _, _, _, _, hr34v1, hr40v6, hq0, hs0⟩ := hopen
  have h := T92_rho_sig_nonneg F hC ht hx3 hg5 hPhiA hr34v1 hr40v6
  exact ⟨h.1, hq0, h.2, hs0⟩

private theorem pairG_S60_disj {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hb0 : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0) < 0) :
    0 < pairG (frameGram x 1 0 2 6) (pivC (rho70 (frameY x 1 0 2 6)) (sig70 (frameY x 1 0 2 6))) ∨
    0 < pairG (frameGram x 1 0 2 6) (pivC (rho92 (frameY x 1 0 2 6)) (sig92 (frameY x 1 0 2 6))) := by
  let Y := frameY x 1 0 2 6
  have hE := frameE_det_ne_of_fac F
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hb3 : 0 < Y 3 1 := coord_pos_1 F 3 (Or.inl rfl)
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have hbc3 : 0 < Y 3 1 + Y 3 2 - 1 := by linarith
  have hsum : (Y 3 2 * (Y 3 2 - 1)) * pairG (frameGram x 1 0 2 6) (pivC (rho70 Y) (sig70 Y)) +
      (Y 3 1 ^ 2) * pairG (frameGram x 1 0 2 6) (pivC (rho92 Y) (sig92 Y)) +
      (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0) =
      (-(Y 3 1 * Y 3 0 * Y 3 2 * (Y 3 2 - 1))) * frameGram x 1 0 2 6 0 1 +
      (-(Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - 1))) * frameGram x 1 0 2 6 1 2 := by
    have hsym := frameGram_symm x 1 0 2 6
    simp only [pairG, Fin.sum_univ_three]
    have e00 : (Y 3 2 * (Y 3 2 - 1)) * pivC (rho70 Y) (sig70 Y) 0 0 +
        (Y 3 1 ^ 2) * pivC (rho92 Y) (sig92 Y) 0 0 +
        (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * rowL2_note x 1 0 2 6 0 0 0 0 = 0 := by
      simpa [Y] using S60_circuit_id hE 0 0
    have e01 : (Y 3 2 * (Y 3 2 - 1)) * pivC (rho70 Y) (sig70 Y) 0 1 +
        (Y 3 1 ^ 2) * pivC (rho92 Y) (sig92 Y) 0 1 +
        (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * rowL2_note x 1 0 2 6 0 0 0 1 =
        -(Y 3 1 * Y 3 0 * Y 3 2 * (Y 3 2 - 1)) / 2 := by
      simpa [Y] using S60_circuit_id hE 0 1
    have e02 : (Y 3 2 * (Y 3 2 - 1)) * pivC (rho70 Y) (sig70 Y) 0 2 +
        (Y 3 1 ^ 2) * pivC (rho92 Y) (sig92 Y) 0 2 +
        (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * rowL2_note x 1 0 2 6 0 0 0 2 = 0 := by
      simpa [Y] using S60_circuit_id hE 0 2
    have e10 : (Y 3 2 * (Y 3 2 - 1)) * pivC (rho70 Y) (sig70 Y) 1 0 +
        (Y 3 1 ^ 2) * pivC (rho92 Y) (sig92 Y) 1 0 +
        (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * rowL2_note x 1 0 2 6 0 0 1 0 =
        -(Y 3 1 * Y 3 0 * Y 3 2 * (Y 3 2 - 1)) / 2 := by
      simpa [Y] using S60_circuit_id hE 1 0
    have e11 : (Y 3 2 * (Y 3 2 - 1)) * pivC (rho70 Y) (sig70 Y) 1 1 +
        (Y 3 1 ^ 2) * pivC (rho92 Y) (sig92 Y) 1 1 +
        (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * rowL2_note x 1 0 2 6 0 0 1 1 = 0 := by
      simpa [Y] using S60_circuit_id hE 1 1
    have e12 : (Y 3 2 * (Y 3 2 - 1)) * pivC (rho70 Y) (sig70 Y) 1 2 +
        (Y 3 1 ^ 2) * pivC (rho92 Y) (sig92 Y) 1 2 +
        (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * rowL2_note x 1 0 2 6 0 0 1 2 =
        -(Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - 1)) / 2 := by
      simpa [Y] using S60_circuit_id hE 1 2
    have e20 : (Y 3 2 * (Y 3 2 - 1)) * pivC (rho70 Y) (sig70 Y) 2 0 +
        (Y 3 1 ^ 2) * pivC (rho92 Y) (sig92 Y) 2 0 +
        (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * rowL2_note x 1 0 2 6 0 0 2 0 = 0 := by
      simpa [Y] using S60_circuit_id hE 2 0
    have e21 : (Y 3 2 * (Y 3 2 - 1)) * pivC (rho70 Y) (sig70 Y) 2 1 +
        (Y 3 1 ^ 2) * pivC (rho92 Y) (sig92 Y) 2 1 +
        (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * rowL2_note x 1 0 2 6 0 0 2 1 =
        -(Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - 1)) / 2 := by
      simpa [Y] using S60_circuit_id hE 2 1
    have e22 : (Y 3 2 * (Y 3 2 - 1)) * pivC (rho70 Y) (sig70 Y) 2 2 +
        (Y 3 1 ^ 2) * pivC (rho92 Y) (sig92 Y) 2 2 +
        (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) * rowL2_note x 1 0 2 6 0 0 2 2 = 0 := by
      simpa [Y] using S60_circuit_id hE 2 2
    have hG01 : frameGram x 1 0 2 6 1 0 = frameGram x 1 0 2 6 0 1 := hsym 1 0
    have hG12 : frameGram x 1 0 2 6 2 1 = frameGram x 1 0 2 6 1 2 := hsym 2 1
    linear_combination frameGram x 1 0 2 6 0 0 * e00 + frameGram x 1 0 2 6 0 1 * e01 +
      frameGram x 1 0 2 6 0 2 * e02 + frameGram x 1 0 2 6 1 0 * e10 +
      frameGram x 1 0 2 6 1 1 * e11 + frameGram x 1 0 2 6 1 2 * e12 +
      frameGram x 1 0 2 6 2 0 * e20 + frameGram x 1 0 2 6 2 1 * e21 +
      frameGram x 1 0 2 6 2 2 * e22 -
      (Y 3 1 * Y 3 0 * Y 3 2 * (Y 3 2 - 1) / 2) * hG01 -
      (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - 1) / 2) * hG12
  have hG01 : frameGram x 1 0 2 6 0 1 ≤ 0 := hGo 0 1 (by decide)
  have hG12 : frameGram x 1 0 2 6 1 2 ≤ 0 := hGo 1 2 (by decide)
  have hrhs : 0 ≤ (-(Y 3 1 * Y 3 0 * Y 3 2 * (Y 3 2 - 1))) * frameGram x 1 0 2 6 0 1 +
      (-(Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - 1))) * frameGram x 1 0 2 6 1 2 := by
    have hp1 : 0 ≤ Y 3 1 * Y 3 0 * Y 3 2 * (Y 3 2 - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hb3.le ha3.le) (by linarith)) (by linarith)
    have hp2 : 0 ≤ Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hb3.le (by linarith)) hbc3.le) (by linarith)
    have t1 : 0 ≤ (-(Y 3 1 * Y 3 0 * Y 3 2 * (Y 3 2 - 1))) * frameGram x 1 0 2 6 0 1 :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hG01
    have t2 : 0 ≤ (-(Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - 1))) * frameGram x 1 0 2 6 1 2 :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hG12
    linarith
  have hb0_term : (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1)) *
      pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (mul_pos hb3 (by linarith)) hbc3) hb0
  have hpos_sum : 0 < (Y 3 2 * (Y 3 2 - 1)) * pairG (frameGram x 1 0 2 6) (pivC (rho70 Y) (sig70 Y)) +
      (Y 3 1 ^ 2) * pairG (frameGram x 1 0 2 6) (pivC (rho92 Y) (sig92 Y)) := by linarith
  by_contra hnone
  push Not at hnone
  have h1 : (Y 3 2 * (Y 3 2 - 1)) * pairG (frameGram x 1 0 2 6) (pivC (rho70 Y) (sig70 Y)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hnone.1
  have h2 : (Y 3 1 ^ 2) * pairG (frameGram x 1 0 2 6) (pivC (rho92 Y) (sig92 Y)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hnone.2
  linarith

/-- **Corollary `tailCert_20_of_TH`:** discharges `TailCert x 2 0` (note choice `20`) on `T ∧ H`
via Support 60 (`T70 T92 b0 u1 u3`). -/
theorem tailCert_20_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (q0_70 s0_70 q0_92 s0_92 : Fin 3 → ℝ)
    (hopen : S60Open (frameY x 1 0 2 6) q0_70 s0_70 q0_92 s0_92)
    (htie : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 2 0 := by
  intro hE hGo _ _ _ hfail2
  have hb0_le : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL hfail2
  rcases lt_or_eq_of_le hb0_le with hb0_lt | hb0_eq
  · rcases pairG_S60_disj F hC hg5 hGo hb0_lt with hp70 | hp92
    · have hpiv := pivValid_T70_of_TH F hC hs hx3 hg1 hPhiB q0_70 s0_70 q0_92 s0_92 hopen
      exact pivLeaf_poly x 1 0 2 6 hE (EdgeViewLink.inj_of_fac24 F) (k := 5) (by norm_num)
        c70 c70_inj (rho70 (frameY x 1 0 2 6)) (sig70 (frameY x 1 0 2 6)) q0_70 s0_70
        hpiv.1 hpiv.2.1 hpiv.2.2.1 hpiv.2.2.2 hp70
    · have hpiv := pivValid_T92_of_TH F hC ht hx3 hg5 hPhiA q0_70 s0_70 q0_92 s0_92 hopen
      exact pivLeaf_poly x 1 0 2 6 hE (EdgeViewLink.inj_of_fac24 F) (k := 4) (by norm_num)
        c92 c410_inj (rho92 (frameY x 1 0 2 6)) (sig92 (frameY x 1 0 2 6)) q0_92 s0_92
        hpiv.1 hpiv.2.1 hpiv.2.2.1 hpiv.2.2.2 hp92
  · exact htie hb0_eq

/-! ### 5. HT100: Discharging `S0Open` and `S60Open` on `T ∧ H` -/

section HT100

open Classical in
/-- Generic strict perturbation `u + ε • v` for any finite family of linear functionals `f a`
that are `≥ 0` on `u` and `> 0` on `v` wherever `f a u = 0`. -/
noncomputable def strictPerturb {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → (Fin 3 → ℝ) → ℝ) (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let m := S.inf' hS fun a => if f a u = 0 then f a v else f a u
  let M := S.sup' hS fun a => |f a v|
  u + (m / (2 * (1 + M))) • v

open Classical in
theorem strictPerturb_pos {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → (Fin 3 → ℝ) → ℝ)
    (hlin : ∀ a w1 w2 c, f a (w1 + c • w2) = f a w1 + c * f a w2)
    (u v : Fin 3 → ℝ)
    (hnn : ∀ a ∈ S, 0 ≤ f a u)
    (hpos : ∀ a ∈ S, f a u = 0 → 0 < f a v) :
    ∀ a ∈ S, 0 < f a (strictPerturb S hS f u v) := by
  intro a ha
  dsimp only [strictPerturb]
  set m := S.inf' hS fun b => if f b u = 0 then f b v else f b u
  set M := S.sup' hS fun b => |f b v|
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro b hb
    by_cases h0 : f b u = 0
    · simp [h0, hpos b hb h0]
    · simp [h0, lt_of_le_of_ne (hnn b hb) (Ne.symm h0)]
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (Finset.le_sup' (fun b => |f b v|) ha)
  have hden : 0 < 2 * (1 + M) := by linarith
  have heps : 0 < m / (2 * (1 + M)) := div_pos hm_pos hden
  rw [hlin a u v _]
  by_cases ha0 : f a u = 0
  · rw [ha0, zero_add]
    exact mul_pos heps (hpos a ha ha0)
  · have hau : 0 < f a u := lt_of_le_of_ne (hnn a ha) (Ne.symm ha0)
    have hma : m ≤ f a u := by
      have hle := Finset.inf'_le (fun b => if f b u = 0 then f b v else f b u) ha
      simpa [ha0] using hle
    have haM : |f a v| ≤ M := Finset.le_sup' (fun b => |f b v|) ha
    have hbd : -(m / 2) ≤ (m / (2 * (1 + M))) * f a v := by
      have h1 : |f a v| ≤ 1 + M := by linarith
      have h2 : -(1 + M) ≤ f a v := neg_le_of_abs_le h1
      have h3 : (m / (2 * (1 + M))) * (-(1 + M)) ≤ (m / (2 * (1 + M))) * f a v :=
        mul_le_mul_of_nonneg_left h2 heps.le
      have h4 : (m / (2 * (1 + M))) * (-(1 + M)) = -(m / 2) := by
        field_simp [show (1 + M : ℝ) ≠ 0 by linarith]
      linarith
    linarith

noncomputable def qPairs5 : Finset (ZMod 5 × Fin 7) := Finset.univ
noncomputable def qPairs4 : Finset (ZMod 4 × Fin 7) := Finset.univ

theorem qPairs5_ne : (qPairs5.filter fun p : ZMod 5 × Fin 7 =>
    p.2 ≠ c3 p.1 ∧ p.2 ≠ c3 (p.1 + 1)).Nonempty :=
  ⟨(0, 2), by decide⟩

theorem qPairs4_ne : (qPairs4.filter fun p : ZMod 4 × Fin 7 =>
    p.2 ≠ c412 p.1 ∧ p.2 ≠ c412 (p.1 + 1)).Nonempty :=
  ⟨(0, 1), by decide⟩

theorem qPairs70_ne : (qPairs5.filter fun p : ZMod 5 × Fin 7 =>
    p.2 ≠ c70 p.1 ∧ p.2 ≠ c70 (p.1 + 1)).Nonempty :=
  ⟨(0, 2), by decide⟩

theorem qPairs92_ne : (qPairs4.filter fun p : ZMod 4 × Fin 7 =>
    p.2 ≠ c92 p.1 ∧ p.2 ≠ c92 (p.1 + 1)).Nonempty :=
  ⟨(0, 1), by decide⟩

private theorem det_edge_lin (Y : Fin 7 → Fin 3 → ℝ) {k : ℕ} (cyc : ZMod k → Fin 7)
    (p : ZMod k × Fin 7) (w1 w2 : Fin 3 → ℝ) (c : ℝ) :
    (Matrix.of ![Y (cyc (p.1 + 1)) - Y (cyc p.1), Y p.2 - Y (cyc p.1), w1 + c • w2]).det =
      (Matrix.of ![Y (cyc (p.1 + 1)) - Y (cyc p.1), Y p.2 - Y (cyc p.1), w1]).det +
      c * (Matrix.of ![Y (cyc (p.1 + 1)) - Y (cyc p.1), Y p.2 - Y (cyc p.1), w2]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem omega_edge_lin (Y : Fin 7 → Fin 3 → ℝ) {k : ℕ} (cyc : ZMod k → Fin 7)
    (i : ZMod k) (w1 w2 : Fin 3 → ℝ) (c : ℝ) :
    RimCell.omega (w1 + c • w2) (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) =
      RimCell.omega w1 (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) +
      c * RimCell.omega w2 (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) := by
  simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Explicit strict witnesses for `T3` in `S0Open`. -/
noncomputable def q0_3_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  strictPerturb (qPairs5.filter fun p => p.2 ≠ c3 p.1 ∧ p.2 ≠ c3 (p.1 + 1)) qPairs5_ne
    (fun p v => (Matrix.of ![Y (c3 (p.1 + 1)) - Y (c3 p.1), Y p.2 - Y (c3 p.1), v]).det)
    (rho3 Y) (Y 0 - Y 6)

noncomputable def s0_3_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  strictPerturb Finset.univ ⟨0, Finset.mem_univ _⟩
    (fun i v => RimCell.omega v (Y (c3 (i + 1)) - Y (c3 i)) (Y (c3 (i + 2)) - Y (c3 i)))
    (sig3 Y) (Y 1 - Y 6)

noncomputable def vq_412 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  let d1 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  let d2 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
  ![d2 + (Y 3 0 + 1) * d1, d1, 0]

/-- Explicit strict witnesses for `T412` in `S0Open`. -/
noncomputable def q0_412_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  strictPerturb (qPairs4.filter fun p => p.2 ≠ c412 p.1 ∧ p.2 ≠ c412 (p.1 + 1)) qPairs4_ne
    (fun p v => (Matrix.of ![Y (c412 (p.1 + 1)) - Y (c412 p.1), Y p.2 - Y (c412 p.1), v]).det)
    (rho412 Y) (vq_412 Y)

noncomputable def s0_412_TH (Y : Fin 7 → Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  strictPerturb Finset.univ ⟨0, Finset.mem_univ _⟩
    (fun i v => RimCell.omega v (Y (c412 (i + 1)) - Y (c412 i)) (Y (c412 (i + 2)) - Y (c412 i)))
    (sig412 Y) ((Y 4 - Y 3) + s • (Y 4 - Y 0))

noncomputable def vq_70 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  let d1 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  let d2 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
  ![-(d2 + (Y 3 0 + 1) * d1), d1, 0]

/-- Explicit strict witnesses for `T70` in `S60Open`. -/
noncomputable def q0_70_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  strictPerturb (qPairs5.filter fun p => p.2 ≠ c70 p.1 ∧ p.2 ≠ c70 (p.1 + 1)) qPairs70_ne
    (fun p v => (Matrix.of ![Y (c70 (p.1 + 1)) - Y (c70 p.1), Y p.2 - Y (c70 p.1), v]).det)
    (rho70 Y) (vq_70 Y)

noncomputable def s0_70_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  strictPerturb Finset.univ ⟨0, Finset.mem_univ _⟩
    (fun i v => RimCell.omega v (Y (c70 (i + 1)) - Y (c70 i)) (Y (c70 (i + 2)) - Y (c70 i)))
    (sig70 Y) ![0, 1, 0]

noncomputable def vq_92 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  let d1 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  let d6 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  ![d6 + (Y 3 0 + 1) * d1, 0, d1]

/-- Explicit strict witnesses for `T92` in `S60Open`. -/
noncomputable def q0_92_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  strictPerturb (qPairs4.filter fun p => p.2 ≠ c92 p.1 ∧ p.2 ≠ c92 (p.1 + 1)) qPairs92_ne
    (fun p v => (Matrix.of ![Y (c92 (p.1 + 1)) - Y (c92 p.1), Y p.2 - Y (c92 p.1), v]).det)
    (rho92 Y) (vq_92 Y)

noncomputable def s0_92_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  strictPerturb Finset.univ ⟨0, Finset.mem_univ _⟩
    (fun i v => RimCell.omega v (Y (c92 (i + 1)) - Y (c92 i)) (Y (c92 (i + 2)) - Y (c92 i)))
    (sig92 Y) ![1, 1, 0]

set_option maxHeartbeats 2000000 in
/-- **HT100 (`s0Open_of_TH`):** discharges all 9 conjuncts of `S0Open` on `T ∧ H`
with explicit strict witnesses `q0_3_TH, s0_3_TH, q0_412_TH, s0_412_TH`. -/
theorem s0Open_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    S0Open Y (q0_3_TH Y) (s0_3_TH Y) (q0_412_TH Y) (s0_412_TH Y s) := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k; have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  have hs1 : 1 ≤ s := s_ge_one F hC hs ht hx3 hg5 hg6
  have ht1 : 1 ≤ t := t_ge_one F hC hs ht hx3 hg1 hg3
  have hb3 : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa [Y] using hc.symm ▸ this
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hc4 : 0 < Y 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have hb5 : 0 < Y 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hd0345_1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := d0345_pos F 1 (Or.inl rfl)
  have hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := d236_pos F 1 (Or.inr (Or.inl rfl))
  have hg1d := g1_det_nonneg F hg1
  have hg5d := g5_det_nonneg F hg5
  -- 1. T3 r34v1: t * PhiA + (Y 3 1 + Y 3 2 - 1) * ((s - 1) * Y 4 2 + t * Y 5 2) > 0
  have hr34v1 : 0 ≤ (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho3 Y]).det := by
    have hid : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho3 Y]).det =
        t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * ((s - 1) * Y 4 2 + t * Y 5 2) := by
      rw [rho3_eq Y Y0 Y1 Y2 Y6]
      dsimp only [PhiA]; rw [Y0, Y1, Y2, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1, Y2, Y6]
      ring
    rw [hid]
    have h1 : 0 ≤ t * PhiA Y := mul_nonneg ht.le hPhiA
    have h2 : 0 ≤ (Y 3 1 + Y 3 2 - 1) * ((s - 1) * Y 4 2 + t * Y 5 2) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) hc4.le) (mul_nonneg ht.le hc5.le))
    linarith
  -- 2. T3 r40v6: ((Y 3 1 - 1)*(Y 4 0 + Y 4 2 - 1) - Y 4 1*(Y 3 0 + Y 3 2)) + Y 3 2*(Y 4 0 + Y 4 2 - 1) + Y 4 1*Y 3 2 > 0
  have hr40v6 : 0 ≤ (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho3 Y]).det := by
    have hg1' : 0 ≤ (Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2) := by
      have hg1d' : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := hg1d
      rw [Y0, Y2, Y6] at hg1d'
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg1d'
      linarith
    have ha4c4 : 0 < Y 4 0 + Y 4 2 - 1 := by
      have hpos : 0 < Y 4 1 * (Y 3 0 + Y 3 2) := mul_pos hb4 (by linarith)
      nlinarith
    have hid : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho3 Y]).det =
        ((Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2)) +
        Y 3 2 * (Y 4 0 + Y 4 2 - 1) + Y 4 1 * Y 3 2 := by
      rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]
    nlinarith [mul_pos (by linarith : 0 < Y 3 2) ha4c4, mul_pos hb4 (by linarith : 0 < Y 3 2)]
  -- 3. T3 om3: t * d0345(1) + (s - 1)*Y 4 2 + t*Y 5 2 > 0
  have hom3 : 0 ≤ RimCell.omega (sig3 Y) (Y 3 - Y 2) (Y 4 - Y 2) := by
    have hs3 : sig3 Y = ![1, 0, 0] := by
      ext c; rcases z3 c with rfl | rfl | rfl <;>
        (simp only [sig3, nu3, zmod5_add1, zmod5_add2, c3_eval, Y0, Y1, Y2, cross3,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)
    have hid : RimCell.omega (sig3 Y) (Y 3 - Y 2) (Y 4 - Y 2) =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det + (s - 1) * Y 4 2 + t * Y 5 2 := by
      rw [hs3, Y0, Y1, Y2]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1, Y2]; ring
    rw [hid]
    nlinarith [mul_pos ht hd0345_1, mul_nonneg (by linarith : 0 ≤ s - 1) hc4.le, mul_pos ht hc5]
  -- 6. T412 r05v2: ((Y 3 2 - 1)*(Y 5 0 + Y 5 1 - 1) - Y 5 2*(Y 3 0 + Y 3 1)) + Y 3 1*(Y 5 0 + Y 5 1 - 1) + Y 5 2*Y 3 1 > 0
  have hr05v2 : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rho412 Y]).det := by
    have hg5' : 0 ≤ (Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 3 0 + Y 3 1) := by
      have hg5d' : 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := hg5d
      rw [Y0, Y2, Y6] at hg5d'
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg5d'
      linarith
    have ha5b5 : 0 < Y 5 0 + Y 5 1 - 1 := by
      have hpos : 0 < Y 5 2 * (Y 3 0 + Y 3 1) := mul_pos hc5 (by linarith)
      nlinarith
    have hid : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rho412 Y]).det =
        ((Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 3 0 + Y 3 1)) +
        Y 3 1 * (Y 5 0 + Y 5 1 - 1) + Y 5 2 * Y 3 1 := by
      rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]
    nlinarith [mul_pos (by linarith : 0 < Y 3 1) ha5b5, mul_pos hc5 (by linarith : 0 < Y 3 1)]
  -- 7. T412 r53v1: s * PhiB + (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) > 0
  have hr53v1 : 0 ≤ (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, rho412 Y]).det := by
    have hid : (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, rho412 Y]).det =
        s * PhiB Y + (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) := by
      rw [rho412_eq Y Y0 Y1 Y2 Y6]
      dsimp only [PhiB]; rw [Y0, Y1, Y2, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1, Y2, Y6]
      ring
    rw [hid]
    have h1 : 0 ≤ s * PhiB Y := mul_nonneg hs.le hPhiB
    have h2 : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg hs.le hb4.le) (mul_nonneg (by linarith) hb5.le))
    linarith
  -- Strict witnesses via strictPerturb_pos
  have hT3 := T3_rho_sig_nonneg F hC ht hx3 hg5 hPhiA hr34v1 hr40v6 hom3
  have hT412 := T412_rho_sig_nonneg F hC hs hx3 hg1 hPhiB hr05v2 hr53v1
  have hst1 : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hd0345_2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hd0345_6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := d0345_pos F 6 (Or.inr (Or.inr rfl))
  have hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := d236_pos F 0 (Or.inl rfl)
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := d236_pos F 4 (Or.inr (Or.inr (Or.inl rfl)))
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := d236_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
  have hds412 : 0 < ds412 Y := ds412_pos F hs hx3
  have hq0_3 : ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c3 i → w ≠ c3 (i + 1) →
      0 < (Matrix.of ![Y (c3 (i + 1)) - Y (c3 i), Y w - Y (c3 i), q0_3_TH Y]).det := by
    intro i w hw0 hw1
    have hmem : (i, w) ∈ qPairs5.filter fun p => p.2 ≠ c3 p.1 ∧ p.2 ≠ c3 (p.1 + 1) := by
      simp [qPairs5, hw0, hw1]
    refine strictPerturb_pos _ qPairs5_ne
      (fun p v => (Matrix.of ![Y (c3 (p.1 + 1)) - Y (c3 p.1), Y p.2 - Y (c3 p.1), v]).det)
      (fun p w1 w2 c => det_edge_lin Y c3 p w1 w2 c)
      (rho3 Y) (Y 0 - Y 6)
      (fun p hp => by
        simp only [qPairs5, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa [Y] using hT3.1 p.1 p.2 hp.1 hp.2)
      (fun p hp hz => by
        simp only [qPairs5, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 := hp.1; have h2 := hp.2
        rcases zc5 p.1 with hp1 | hp1 | hp1 | hp1 | hp1 <;> rw [hp1] at h1 h2 hz ⊢ <;>
          simp only [zmod5_add1, c3_eval] at h1 h2 hz ⊢ <;>
          rcases zw7 p.2 with hw | hw | hw | hw | hw | hw | hw <;> rw [hw] at h1 h2 hz ⊢
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rw [Y0, Y1, Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; norm_num
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith [mul_pos (by linarith : 0 < Y 3 1 + Y 3 2 - 1) hc4]
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith [mul_pos (by linarith : 0 < Y 3 1 + Y 3 2 - 1) hc5]
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
        · rw [Y0, Y1, Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; norm_num
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y1, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y1, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith [mul_pos ha3 hc4]
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y1, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith [mul_pos ha3 hc5]
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y1, Y2, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact ha3
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_0
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_1
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · have heq : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 6]).det =
              (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [heq]; exact hd236_0
        · have hid : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 0 - Y 6]).det =
              t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos ht hd0345_6
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho3 Y]).det =
              t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * ((s - 1) * Y 4 2 + t * Y 5 2) := by
            rw [rho3_eq Y Y0 Y1 Y2 Y6]; dsimp only [PhiA]; rw [Y0, Y1, Y2, Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]
          have : 0 < (Y 3 1 + Y 3 2 - 1) * ((s - 1) * Y 4 2 + t * Y 5 2) :=
            mul_pos (by linarith) (by nlinarith [mul_nonneg (by linarith) hc4.le, mul_pos ht hc5])
          nlinarith [mul_nonneg ht.le hPhiA]
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y2]
          have hid : (Matrix.of ![Y 4 - Y 3, ![0, 1, 0] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exact absurd rfl h1
        · exact absurd rfl h2
        · have hid : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, Y 0 - Y 6]).det =
              (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (by linarith) hd0345_6
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y6]
          have hid : (Matrix.of ![Y 4 - Y 3, ![0, 0, 1] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith [mul_pos ha3 hc4]
        · have hid : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, Y 0 - Y 6]).det =
              t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos ht hd0345_6
        · exact absurd rfl h1
        · have hid : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, Y 0 - Y 6]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact hd0345_6
        · exfalso; apply ne_of_gt _ hz
          have hg1' : 0 ≤ (Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2) := by
            have hg1d' : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := hg1d
            rw [Y0, Y2, Y6] at hg1d'
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg1d'; linarith
          have ha4c4 : 0 < Y 4 0 + Y 4 2 - 1 := by
            nlinarith [mul_pos hb4 (by linarith : 0 < Y 3 0 + Y 3 2)]
          rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          nlinarith [mul_pos (by linarith : 0 < Y 3 2) ha4c4, mul_pos hb4 (by linarith : 0 < Y 3 2)])
      (i, w) hmem
  have hs0_3 : ∀ i : ZMod 5, 0 < RimCell.omega (s0_3_TH Y) (Y (c3 (i + 1)) - Y (c3 i))
      (Y (c3 (i + 2)) - Y (c3 i)) := by
    intro i
    refine strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
      (fun j v => RimCell.omega v (Y (c3 (j + 1)) - Y (c3 j)) (Y (c3 (j + 2)) - Y (c3 j)))
      (fun j w1 w2 c => omega_edge_lin Y c3 j w1 w2 c) (sig3 Y) (Y 1 - Y 6)
      (fun j _ => by simpa [Y] using hT3.2 j)
      (fun j _ hz => by
        have hs3 : sig3 Y = ![1, 0, 0] := by
          ext c; rcases z3 c with rfl | rfl | rfl <;>
            (simp only [sig3, nu3, zmod5_add1, zmod5_add2, c3_eval, Y0, Y1, Y2, cross3,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)
        rcases zc5 j with rfl | rfl | rfl | rfl | rfl <;>
          simp only [zmod5_add1, zmod5_add2, c3_eval] at hz ⊢
        · rw [Y0, Y1, Y2, Y6]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; norm_num
        · exfalso; apply ne_of_gt _ hz; rw [hs3, Y1, Y2]
          simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
        · exfalso; apply ne_of_gt _ hz
          have hid : RimCell.omega (sig3 Y) (Y 3 - Y 2) (Y 4 - Y 2) =
              t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det + (s - 1) * Y 4 2 + t * Y 5 2 := by
            rw [hs3, Y0, Y1, Y2]
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1, Y2]; ring
          rw [hid]
          nlinarith [mul_pos ht hd0345_1, mul_nonneg (by linarith : 0 ≤ s - 1) hc4.le, mul_pos ht hc5]
        · exfalso; apply ne_of_gt _ hz
          have hid : RimCell.omega (sig3 Y) (Y 4 - Y 3) (Y 0 - Y 3) =
              t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            rw [hs3, Y0, Y1]
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1]; ring
          rw [hid]; exact mul_pos ht hd0345_1
        · rw [Y0, Y1, Y6]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact hb4)
      i (Finset.mem_univ _)
  have hq0_412 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c412 i → w ≠ c412 (i + 1) →
      0 < (Matrix.of ![Y (c412 (i + 1)) - Y (c412 i), Y w - Y (c412 i), q0_412_TH Y]).det := by
    intro i w hw0 hw1
    have hmem : (i, w) ∈ qPairs4.filter fun p => p.2 ≠ c412 p.1 ∧ p.2 ≠ c412 (p.1 + 1) := by
      simp [qPairs4, hw0, hw1]
    refine strictPerturb_pos _ qPairs4_ne
      (fun p v => (Matrix.of ![Y (c412 (p.1 + 1)) - Y (c412 p.1), Y p.2 - Y (c412 p.1), v]).det)
      (fun p w1 w2 c => det_edge_lin Y c412 p w1 w2 c)
      (rho412 Y) (vq_412 Y)
      (fun p hp => by
        simp only [qPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa [Y] using hT412.1 p.1 p.2 hp.1 hp.2)
      (fun p hp hz => by
        simp only [qPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 := hp.1; have h2 := hp.2
        have hvq_cut : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -(vq_412 Y)]).det := by
          dsimp only [vq_412]
          have hid : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0,
              -![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              (Y 3 0 + 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det ^ 2 := by
            rw [Y0, Y1, Y2]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by linarith) (sq_pos_of_pos hd0345_1)
        rcases zc4 p.1 with hp1 | hp1 | hp1 | hp1 <;> rw [hp1] at h1 h2 hz ⊢ <;>
          simp only [zmod4_add1, c412_eval] at h1 h2 hz ⊢ <;>
          rcases zw7 p.2 with hw | hw | hw | hw | hw | hw | hw <;> rw [hw] at h1 h2 hz ⊢
        · exact absurd rfl h1
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith
        · exfalso; apply ne_of_gt _ hz
          have hg5' : 0 ≤ (Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 3 0 + Y 3 1) := by
            have hg5d' : 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := hg5d
            rw [Y0, Y2, Y6] at hg5d'
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg5d'; linarith
          have ha5b5 : 0 < Y 5 0 + Y 5 1 - 1 := by nlinarith [mul_pos hc5 (by linarith : 0 < Y 3 0 + Y 3 1)]
          rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          nlinarith [mul_pos (by linarith : 0 < Y 3 1) ha5b5, mul_pos hc5 (by linarith : 0 < Y 3 1)]
        · have hid : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, vq_412 Y]).det =
              s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -(vq_412 Y)]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos hs hvq_cut
        · have hid : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, vq_412 Y]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -(vq_412 Y)]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]; ring
          rw [hid]; exact hvq_cut
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
          nlinarith [mul_pos hb5 (by linarith : 0 < Y 3 0 + Y 3 1 + Y 3 2 - 1)]
        · have hid : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, vq_412 Y]).det =
              s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -(vq_412 Y)]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos hs hvq_cut
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, rho412 Y]).det =
              s * PhiB Y + (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) := by
            rw [rho412_eq Y Y0 Y1 Y2 Y6]; dsimp only [PhiB]; rw [Y0, Y1, Y2, Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1, Y2, Y6]; ring
          rw [hid]
          have ht1' : 0 ≤ t - 1 := by linarith
          have hpos : 0 < (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) :=
            mul_pos (by linarith) (add_pos_of_pos_of_nonneg (mul_pos hs hb4) (mul_nonneg ht1' hb5.le))
          exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hPhiB) hpos
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6, Y2]
          have hid : (Matrix.of ![Y 3 - Y 5, ![0, 1, 0] - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              (Y 3 1 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · exact absurd rfl h2
        · have hid : (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, vq_412 Y]).det =
              (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -(vq_412 Y)]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (s_add_t_gt_one F hx3) hvq_cut
        · exact absurd rfl h1
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_0
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_1
        · dsimp only [vq_412]
          have hid2 : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3,
              ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
              (Y 3 0 * (Y 3 1 + Y 3 2 - 2) + (Y 3 1 + Y 3 2 - 1)) *
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2, Y6]; ring
          rw [hid2]
          have h12 : 0 < Y 3 1 + Y 3 2 - 2 := by linarith only [hb3, hc3]
          have hp1 : 0 < (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det :=
            mul_pos (by linarith only [hb3, hc3]) hd0345_2
          have hp2 : 0 < (Y 3 0 * (Y 3 1 + Y 3 2 - 2) + (Y 3 1 + Y 3 2 - 1)) *
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det :=
            mul_pos (add_pos (mul_pos ha3 h12) (by linarith only [hb3, hc3])) hd0345_1
          exact add_pos hp1 hp2
        · exact absurd rfl h1
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (lt_trans zero_lt_one hb3) hd236_4
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (lt_trans zero_lt_one hb3) hd236_5
        · exact absurd rfl h2
        · exact absurd rfl h2
        · dsimp only [vq_412]
          have hid : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6,
              ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y6]; ring
          rw [hid]; exact hd0345_1
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y2, Y6]
          linarith only [ha3, hb3, hc3]
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Y 3 0 + Y 3 1 + Y 3 2 - 1) := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y6]; ring
          rw [hid]; exact mul_pos (lt_trans zero_lt_one hb3) (by linarith only [ha3, hb3, hc3])
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 4 1 * (Y 3 0 + Y 3 1 + Y 3 2 - 1) := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y6]; ring
          rw [hid]; exact mul_pos hb4 (by linarith only [ha3, hb3, hc3])
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 5 1 * (Y 3 0 + Y 3 1 + Y 3 2 - 1) := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y6]; ring
          rw [hid]; exact mul_pos hb5 (by linarith only [ha3, hb3, hc3])
        · exact absurd rfl h1)
      (i, w) hmem
  have hs0_412 : ∀ i : ZMod 4, 0 < RimCell.omega (s0_412_TH Y s) (Y (c412 (i + 1)) - Y (c412 i))
      (Y (c412 (i + 2)) - Y (c412 i)) := by
    intro i
    refine strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
      (fun j v => RimCell.omega v (Y (c412 (j + 1)) - Y (c412 j)) (Y (c412 (j + 2)) - Y (c412 j)))
      (fun j w1 w2 c => omega_edge_lin Y c412 j w1 w2 c) (sig412 Y) ((Y 4 - Y 3) + s • (Y 4 - Y 0))
      (fun j _ => by simpa [Y] using hT412.2 j)
      (fun j _ hz => by
        rcases zc4 j with rfl | rfl | rfl | rfl <;>
          simp only [zmod4_add1, zmod4_add2, c412_eval] at hz ⊢
        · exfalso; apply ne_of_gt _ hz
          rw [sig412_eq Y]
          have hid : RimCell.omega (ds412 Y • (Y 0 - Y 6)) (Y 5 - Y 0) (Y 3 - Y 0) =
              ds412 Y * (s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply,
              smul_eq_mul, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos hds412 (mul_pos hs hd0345_6)
        · have hid : RimCell.omega ((Y 4 - Y 3) + s • (Y 4 - Y 0)) (Y 3 - Y 5) (Y 6 - Y 5) =
              (s * t + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (by nlinarith) hd0345_6
        · have hid : RimCell.omega ((Y 4 - Y 3) + s • (Y 4 - Y 0)) (Y 6 - Y 3) (Y 0 - Y 3) =
              (t + s * t) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (by nlinarith) hd0345_6
        · have hid : RimCell.omega ((Y 4 - Y 3) + s • (Y 4 - Y 0)) (Y 0 - Y 6) (Y 5 - Y 6) =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.sub_apply, h3c]; ring
          rw [hid]; exact hd0345_6)
      i (Finset.mem_univ _)
  exact ⟨hr34v1, hr40v6, hom3, hq0_3, hs0_3, hr05v2, hr53v1, hq0_412, hs0_412⟩

/-- **HT100 (`s60Open_of_TH`):** discharges all 9 conjuncts of `S60Open` on `T ∧ H`
with explicit strict witnesses `q0_70_TH, s0_70_TH, q0_92_TH, s0_92_TH`. -/
theorem s60Open_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    S60Open Y (q0_70_TH Y) (s0_70_TH Y) (q0_92_TH Y) (s0_92_TH Y) := by
  intro Y
  have hS0 := s0Open_of_TH F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB
  obtain ⟨hr34v1_3, hr40v6_3, _, _, _, hr05v2_412, hr53v1_412, _, _⟩ := hS0
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k; have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  have hs1 : 1 ≤ s := s_ge_one F hC hs ht hx3 hg5 hg6
  have ht1 : 1 ≤ t := t_ge_one F hC hs ht hx3 hg1 hg3
  have hb3 : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa [Y] using hc.symm ▸ this
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hc4 : 0 < Y 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have hb5 : 0 < Y 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hd0345_1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := d0345_pos F 1 (Or.inl rfl)
  have hd0345_2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hd0345_6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := d0345_pos F 6 (Or.inr (Or.inr rfl))
  have hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := d236_pos F 0 (Or.inl rfl)
  have hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := d236_pos F 1 (Or.inr (Or.inl rfl))
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := d236_pos F 4 (Or.inr (Or.inr (Or.inl rfl)))
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := d236_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
  have hg1d := g1_det_nonneg F hg1
  have hg5d := g5_det_nonneg F hg5
  have hrho70_eq : rho70 Y = -rho412 Y := by
    ext c; rcases z3 c with rfl | rfl | rfl <;>
      (rw [rho70_eq Y Y0 Y1 Y2 Y6, rho412_eq Y Y0 Y1 Y2 Y6]
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply]; try ring)
  have hrho92_eq : rho92 Y = rho3 Y := by
    ext c; rcases z3 c with rfl | rfl | rfl <;>
      rw [rho92_eq Y Y0 Y1 Y2 Y6, rho3_eq Y Y0 Y1 Y2 Y6]
  have hr35v1 : 0 ≤ (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rho70 Y]).det := by
    rw [hrho70_eq]
    have heq : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, -rho412 Y]).det =
        (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]; ring
    rw [heq]; exact hr53v1_412
  have hr50v2 : 0 ≤ (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, rho70 Y]).det := by
    rw [hrho70_eq]
    have heq : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, -rho412 Y]).det =
        (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]; ring
    rw [heq]; exact hr05v2_412
  have hsig70_eq : sig70 Y = ![-Y 3 1, 0, 0] := by
    ext c; rcases z3 c with rfl | rfl | rfl <;>
      (simp only [sig70, nu70, zmod5_add1, zmod5_add2, c70_eval, Y0, Y1, Y6, cross3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]; ring)
  have hsig70 : ∀ i : ZMod 5, 0 ≤ RimCell.omega (sig70 Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i)) := by
    intro i
    rw [hsig70_eq]
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1, zmod5_add2, c70_eval]
    · rw [Y0, Y1, Y6]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
    · rw [Y1, Y6]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
    · rw [Y6]
      have hid : RimCell.omega ![-Y 3 1, 0, 0] (Y 3 - ![0, 0, 1]) (Y 5 - ![0, 0, 1]) =
          Y 3 1 * (s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det +
            s * Y 4 1 + (t - 1) * Y 5 1) := by
        rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
      rw [hid]
      exact mul_nonneg (by linarith) (add_nonneg (add_nonneg (mul_pos hs hd0345_1).le
        (mul_pos hs hb4).le) (mul_nonneg (by linarith) hb5.le))
    · have hid : RimCell.omega ![-Y 3 1, 0, 0] (Y 5 - Y 3) (Y 0 - Y 3) =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det * Y 3 1 := by
        rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
      rw [hid]; exact mul_nonneg (mul_nonneg hs.le hd0345_1.le) (by linarith)
    · rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  have hr34v1 : 0 ≤ (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho92 Y]).det := by
    rw [hrho92_eq]; exact hr34v1_3
  have hr40v6 : 0 ≤ (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho92 Y]).det := by
    rw [hrho92_eq]; exact hr40v6_3
  have hT70 := T70_rho_nonneg F hC hs hx3 hg1 hPhiB hr35v1 hr50v2
  have hT92 := T92_rho_sig_nonneg F hC ht hx3 hg5 hPhiA hr34v1 hr40v6
  have hq0_70 : ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c70 i → w ≠ c70 (i + 1) →
      0 < (Matrix.of ![Y (c70 (i + 1)) - Y (c70 i), Y w - Y (c70 i), q0_70_TH Y]).det := by
    intro i w hw0 hw1
    have hmem : (i, w) ∈ qPairs5.filter fun p => p.2 ≠ c70 p.1 ∧ p.2 ≠ c70 (p.1 + 1) := by
      simp [qPairs5, hw0, hw1]
    refine strictPerturb_pos _ qPairs70_ne
      (fun p v => (Matrix.of ![Y (c70 (p.1 + 1)) - Y (c70 p.1), Y p.2 - Y (c70 p.1), v]).det)
      (fun p w1 w2 c => det_edge_lin Y c70 p w1 w2 c)
      (rho70 Y) (vq_70 Y)
      (fun p hp => by
        simp only [qPairs5, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa [Y] using hT70 p.1 p.2 hp.1 hp.2)
      (fun p hp hz => by
        simp only [qPairs5, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 := hp.1; have h2 := hp.2
        have hvq_cut : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, vq_70 Y]).det := by
          dsimp only [vq_70]
          have hid : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0,
              ![-((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det),
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det *
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
              Y 3 0 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det ^ 2 := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2]; ring
          rw [hid]
          exact add_pos (mul_pos (mul_pos (by norm_num) hd0345_1) hd0345_2)
            (mul_pos ha3 (sq_pos_of_pos hd0345_1))
        rcases zc5 p.1 with hp1 | hp1 | hp1 | hp1 | hp1 <;> rw [hp1] at h1 h2 hz ⊢ <;>
          simp only [zmod5_add1, c70_eval] at h1 h2 hz ⊢ <;>
          rcases zw7 p.2 with hw | hw | hw | hw | hw | hw | hw <;> rw [hw] at h1 h2 hz ⊢
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; linarith
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          nlinarith [mul_pos hb4 (by linarith : 0 < Y 3 0 + Y 3 1 + Y 3 2 - 1)]
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 1 - Y 0, Y 5 - Y 0, rho70 Y]).det =
              Y 5 1 * (Y 3 1 + Y 3 2 - 1) := by
            rw [rho70_eq Y Y0 Y1 Y2 Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1]; ring
          rw [hid]; exact mul_pos hb5 (by linarith)
        · dsimp only [vq_70]
          have hid : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0,
              ![-((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det),
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y6]; ring
          rw [hid]; exact hd0345_1
        · dsimp only [vq_70]
          have hid : (Matrix.of ![Y 6 - Y 1, Y 0 - Y 1,
              ![-((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det),
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y6]; ring
          rw [hid]; exact hd0345_1
        · exact absurd rfl h1
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y1, Y2, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact ha3
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y1, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          exact mul_pos (by linarith) ha3
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y1, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact mul_pos hb4 ha3
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y1, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact mul_pos hb5 ha3
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_0
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 6, Y 1 - Y 6, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_1
        · dsimp only [vq_70]
          have hid : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6,
              ![-((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det),
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              Y 3 0 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det +
              (Y 3 1 + Y 3 2 - 1) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2, Y6]; ring
          rw [hid]
          exact add_pos (mul_pos ha3 hd0345_1)
            (mul_pos (by linarith) (add_pos hd0345_2 (mul_pos (by linarith) hd0345_1)))
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · exact absurd rfl h1
        · have hid : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, vq_70 Y]).det =
              s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, vq_70 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos hs hvq_cut
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rho70 Y]).det =
              s * PhiB Y + (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) := by
            rw [hrho70_eq, rho412_eq Y Y0 Y1 Y2 Y6]; dsimp only [PhiB]; rw [Y0, Y1, Y2, Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]
          have ht1' : 0 ≤ t - 1 := by linarith
          have hpos : 0 < (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) :=
            mul_pos (by linarith) (add_pos_of_pos_of_nonneg (mul_pos hs hb4) (mul_nonneg ht1' hb5.le))
          exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hPhiB) hpos
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y2]
          have hid : (Matrix.of ![Y 5 - Y 3, ![0, 1, 0] - Y 3, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              (Y 3 1 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · exact absurd rfl h1
        · have hid : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, vq_70 Y]).det =
              (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, vq_70 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (s_add_t_gt_one F hx3) hvq_cut
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith
        · exfalso; apply ne_of_gt _ hz
          have hg5' : 0 ≤ (Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 3 0 + Y 3 1) := by
            have hg5d' : 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := hg5d
            rw [Y0, Y2, Y6] at hg5d'
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg5d'; linarith
          have ha5b5 : 0 < Y 5 0 + Y 5 1 - 1 := by nlinarith [mul_pos hc5 (by linarith : 0 < Y 3 0 + Y 3 1)]
          rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          nlinarith [mul_pos (by linarith : 0 < Y 3 1) ha5b5, mul_pos hc5 (by linarith : 0 < Y 3 1)]
        · have hid : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, vq_70 Y]).det =
              s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, vq_70 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos hs hvq_cut
        · have hid : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, vq_70 Y]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, vq_70 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact hvq_cut
        · exact absurd rfl h1
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          nlinarith [mul_pos hb5 (by linarith : 0 < Y 3 0 + Y 3 1 + Y 3 2 - 1)])
      (i, w) hmem
  have hs0_70 : ∀ i : ZMod 5, 0 < RimCell.omega (s0_70_TH Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i)) := by
    intro i
    refine strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
      (fun j v => RimCell.omega v (Y (c70 (j + 1)) - Y (c70 j)) (Y (c70 (j + 2)) - Y (c70 j)))
      (fun j w1 w2 c => omega_edge_lin Y c70 j w1 w2 c) (sig70 Y) ![0, 1, 0]
      (fun j _ => hsig70 j)
      (fun j _ hz => by
        rw [hsig70_eq] at hz
        rcases zc5 j with rfl | rfl | rfl | rfl | rfl <;>
          simp only [zmod5_add1, zmod5_add2, c70_eval] at hz ⊢
        · rw [Y0, Y1, Y6]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; norm_num
        · exfalso; apply ne_of_gt _ hz; rw [Y1, Y6]; simp only [RimCell.omega, Matrix.det_fin_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [Y6]
          have hid : RimCell.omega ![-Y 3 1, 0, 0] (Y 3 - ![0, 0, 1]) (Y 5 - ![0, 0, 1]) =
              Y 3 1 * (s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det +
                s * Y 4 1 + (t - 1) * Y 5 1) := by
            rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]
          have ht1' : 0 ≤ t - 1 := by linarith
          exact mul_pos (by linarith)
            (add_pos_of_pos_of_nonneg (add_pos (mul_pos hs hd0345_1) (mul_pos hs hb4))
              (mul_nonneg ht1' hb5.le))
        · exfalso; apply ne_of_gt _ hz
          have hid : RimCell.omega ![-Y 3 1, 0, 0] (Y 5 - Y 3) (Y 0 - Y 3) =
              s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det * Y 3 1 := by
            rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]; exact mul_pos (mul_pos hs hd0345_1) (by linarith)
        · rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact hc5)
      i (Finset.mem_univ _)
  have hq0_92 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c92 i → w ≠ c92 (i + 1) →
      0 < (Matrix.of ![Y (c92 (i + 1)) - Y (c92 i), Y w - Y (c92 i), q0_92_TH Y]).det := by
    intro i w hw0 hw1
    have hmem : (i, w) ∈ qPairs4.filter fun p => p.2 ≠ c92 p.1 ∧ p.2 ≠ c92 (p.1 + 1) := by
      simp [qPairs4, hw0, hw1]
    refine strictPerturb_pos _ qPairs92_ne
      (fun p v => (Matrix.of ![Y (c92 (p.1 + 1)) - Y (c92 p.1), Y p.2 - Y (c92 p.1), v]).det)
      (fun p w1 w2 c => det_edge_lin Y c92 p w1 w2 c)
      (rho92 Y) (vq_92 Y)
      (fun p hp => by
        simp only [qPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa [Y] using hT92.1 p.1 p.2 hp.1 hp.2)
      (fun p hp hz => by
        simp only [qPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 := hp.1; have h2 := hp.2
        have hvq_cut : 0 < (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, vq_92 Y]).det := by
          dsimp only [vq_92]
          have hid : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4,
              ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]]).det =
              (Y 3 0 + 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det ^ 2 := by
            rw [Y0, Y1, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by linarith) (sq_pos_of_pos hd0345_1)
        rcases zc4 p.1 with hp1 | hp1 | hp1 | hp1 <;> rw [hp1] at h1 h2 hz ⊢ <;>
          simp only [zmod4_add1, c92_eval] at h1 h2 hz ⊢ <;>
          rcases zw7 p.2 with hw | hw | hw | hw | hw | hw | hw <;> rw [hw] at h1 h2 hz ⊢
        · exact absurd rfl h1
        · dsimp only [vq_92]
          have hid : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0,
              ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2]; ring
          rw [hid]; exact hd0345_1
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith [mul_pos ha3 hc4]
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith [mul_pos ha3 hc5]
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y0, Y2, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_0
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_1
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · dsimp only [vq_92]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2,
              ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]]).det =
              (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
              (Y 3 0 * (Y 3 1 + Y 3 2 - 2) + (Y 3 1 + Y 3 2 - 1)) *
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2, Y6]; ring
          rw [hid]
          have h12 : 0 < Y 3 1 + Y 3 2 - 2 := by linarith
          exact add_pos (mul_pos (by linarith) hd0345_6) (mul_pos (by nlinarith) hd0345_1)
        · have hid : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, vq_92 Y]).det =
              t * (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, vq_92 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos ht hvq_cut
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho92 Y]).det =
              t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * ((s - 1) * Y 4 2 + t * Y 5 2) := by
            rw [hrho92_eq, rho3_eq Y Y0 Y1 Y2 Y6]; dsimp only [PhiA]; rw [Y0, Y1, Y2, Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]
          have hs1' : 0 ≤ s - 1 := by linarith
          have hpos : 0 < (Y 3 1 + Y 3 2 - 1) * ((s - 1) * Y 4 2 + t * Y 5 2) :=
            mul_pos (by linarith) (add_pos_of_nonneg_of_pos (mul_nonneg hs1' hc4.le) (mul_pos ht hc5))
          exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le hPhiA) hpos
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y2]
          have hid : (Matrix.of ![Y 4 - Y 3, ![0, 1, 0] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exact absurd rfl h1
        · exact absurd rfl h2
        · have hid : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, vq_92 Y]).det =
              (s + t - 1) * (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, vq_92 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (by linarith [s_add_t_gt_one F hx3]) hvq_cut
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y6]
          have hid : (Matrix.of ![Y 4 - Y 3, ![0, 0, 1] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rho92 Y]).det =
              Y 4 2 * (Y 3 1 + Y 3 2 - 1) := by
            rw [rho92_eq Y Y0 Y1 Y2 Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1]; ring
          rw [hid]; exact mul_pos hc4 (by linarith)
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rho92 Y]).det =
              Y 4 2 * (Y 3 0 + Y 3 1 + Y 3 2 - 1) := by
            rw [rho92_eq Y Y0 Y1 Y2 Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y2]; ring
          rw [hid]; exact mul_pos hc4 (by linarith)
        · have hid : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, vq_92 Y]).det =
              t * (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, vq_92 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos ht hvq_cut
        · exact absurd rfl h1
        · exact hvq_cut
        · exfalso; apply ne_of_gt _ hz
          have hg1' : 0 ≤ (Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2) := by
            have hg1d' : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := hg1d
            rw [Y0, Y2, Y6] at hg1d'
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg1d'; linarith
          have ha4c4 : 0 < Y 4 0 + Y 4 2 - 1 := by
            nlinarith [mul_pos hb4 (by linarith : 0 < Y 3 0 + Y 3 2)]
          have hid : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho92 Y]).det =
              ((Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2)) +
              Y 3 2 * (Y 4 0 + Y 4 2 - 1) + Y 4 1 * Y 3 2 := by
            rw [rho92_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]
          exact add_pos
            (add_pos_of_nonneg_of_pos hg1' (mul_pos (lt_trans zero_lt_one hc3) ha4c4))
            (mul_pos hb4 (lt_trans zero_lt_one hc3)))
      (i, w) hmem
  have hs0_92 : ∀ i : ZMod 4, 0 < RimCell.omega (s0_92_TH Y) (Y (c92 (i + 1)) - Y (c92 i))
      (Y (c92 (i + 2)) - Y (c92 i)) := by
    intro i
    refine strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
      (fun j v => RimCell.omega v (Y (c92 (j + 1)) - Y (c92 j)) (Y (c92 (j + 2)) - Y (c92 j)))
      (fun j w1 w2 c => omega_edge_lin Y c92 j w1 w2 c) (sig92 Y) ![1, 1, 0]
      (fun j _ => by simpa [Y] using hT92.2 j)
      (fun j _ hz => by
        rcases zc4 j with rfl | rfl | rfl | rfl <;>
          simp only [zmod4_add1, zmod4_add2, c92_eval] at hz ⊢
        · have hid : RimCell.omega ![1, 1, 0] (Y 2 - Y 0) (Y 3 - Y 0) = 2 * Y 3 2 := by
            rw [Y0, Y2]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by norm_num) (by linarith only [hc3])
        · exfalso; apply ne_of_gt _ hz; rw [sig92_eq Y Y0 Y2]
          have hid : RimCell.omega ![Y 3 2, -Y 3 2, 0] (Y 3 - Y 2) (Y 4 - Y 2) =
              Y 3 2 * t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y2]; ring
          rw [hid]; exact mul_pos (mul_pos (by linarith only [hc3]) ht) hd0345_2
        · exfalso; apply ne_of_gt _ hz; rw [sig92_eq Y Y0 Y2]
          have hid : RimCell.omega ![Y 3 2, -Y 3 2, 0] (Y 4 - Y 3) (Y 0 - Y 3) =
              Y 3 2 * t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y2]; ring
          rw [hid]; exact mul_pos (mul_pos (by linarith only [hc3]) ht) hd0345_2
        · have hid : RimCell.omega ![1, 1, 0] (Y 0 - Y 4) (Y 2 - Y 4) = 2 * Y 4 2 := by
            rw [Y0, Y2]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by norm_num) hc4)
      i (Finset.mem_univ _)
  exact ⟨hr35v1, hr50v2, hsig70, hq0_70, hs0_70, hr34v1, hr40v6, hq0_92, hs0_92⟩

/-- **HT100 (`tailCert_00_of_TH'`):** `TailCert x 0 0` on `T ∧ H` without `S0Open` hypothesis. -/
theorem tailCert_00_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 0 0 :=
  tailCert_00_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
    (q0_3_TH (frameY x 1 0 2 6)) (s0_3_TH (frameY x 1 0 2 6))
    (q0_412_TH (frameY x 1 0 2 6)) (s0_412_TH (frameY x 1 0 2 6) s)
    (s0Open_of_TH F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB) htie

/-- **HT100 (`tailCert_02_of_TH'`):** `TailCert x 0 2` on `T ∧ H` without `S0Open` hypothesis. -/
theorem tailCert_02_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 0 2 :=
  tailCert_02_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
    (q0_3_TH (frameY x 1 0 2 6)) (s0_3_TH (frameY x 1 0 2 6))
    (q0_412_TH (frameY x 1 0 2 6)) (s0_412_TH (frameY x 1 0 2 6) s)
    (s0Open_of_TH F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB) htie

/-- **HT100 (`tailCert_20_of_TH'`):** `TailCert x 2 0` on `T ∧ H` without `S60Open` hypothesis. -/
theorem tailCert_20_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (htie : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 2 0 :=
  tailCert_20_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
    (q0_70_TH (frameY x 1 0 2 6)) (s0_70_TH (frameY x 1 0 2 6))
    (q0_92_TH (frameY x 1 0 2 6)) (s0_92_TH (frameY x 1 0 2 6))
    (s60Open_of_TH F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB) htie

end HT100

end Minimality.T24.TailS0S60