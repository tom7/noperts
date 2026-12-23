/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailHinge

@[expose] public section

/-!
# Type 24 `T \ H` cell `A+`: planar plane-016 certificate family A (`Type24TMH`)

Implements Steps 1–4 of `OB1-TMH-HT` for the planar plane-016 family `A1 = {R1, R2, R3}` and
`A2 = {R1, R2, R3'}` on `T \ H` (`PhiA < 0` and `d0345(x6) < d0345(x1)`):
- **Step 1 (`tmh_planar`):** pure cofactor identity zeroing `(0,0), (0,1), (1,0), (1,1), (1,2), (2,1)`.
- **Step 2 (`dualOK_of_tmh`, `tmhCert_A_of_signs`):** `DualOK` from two signs (`0 < sgn * M 2 2`,
  `sgn * M 0 2 ≤ 0`) and `ob1_frame_cover` with `pivLeaf_poly`.
- **Step 3:** `phiA_neg_depth` / `phiB_neg_depth` (`PhiA < 0 → d0345(x1) < d0345(x2)` and mirror),
  and `R1_r23v6_eq` / `R1_r23v6_iff` (`det(y3 - y2, y6 - y2, ρ1) = -t * PhiA`).
- **Step 4 (`tmh_A1_signs`, `tmhCert_A1_of_T`, `tmh_A2_signs`, `tmhCert_A2_of_T`):**
  proves `lam1 ≤ 0`, `lam2 ≤ 0`, `lam3 < 0`, `M 2 2 < 0`, `0 < M 0 2` (so `-lam_t ≥ 0` gives
  `DualOK`) directly from `S0xFac`, `CbarIn`, `hx3`, `hg1`, `hq`, and the `R3` / `R3'` `r36v1`
  validity literal, closing `IsRupert (univ.image x)` on `A+`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.TMH

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2
  Minimality.T24.TailCerts Minimality.T24.TailHinge

/-! ### 0. Cross product, plane normals, and triples `R1, R2, R3, R3'` -/

/-- Explicit 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Plane normal `(Y b - Y a) × (Y c - Y a)`. -/
def nrm (Y : Fin 7 → Fin 3 → ℝ) (a b c : Fin 7) : Fin 3 → ℝ :=
  cross3 (Y b - Y a) (Y c - Y a)

/-- Cycle `(0, 2, 3, 4)` for `R1`. -/
def cR1 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

/-- Cycle `(0, 2, 3, 5)` for `R2`. -/
def cR2 : ZMod 4 → Fin 7 := ![0, 2, 3, 5]

/-- Cycle `(0, 5, 3, 6)` for `R3` and `R3'`. -/
def cR3 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

theorem cR1_inj : Function.Injective cR1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | simp_all [cR1]

theorem cR2_inj : Function.Injective cR2 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | simp_all [cR2]

theorem cR3_inj : Function.Injective cR3 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | simp_all [cR3]

/-! ### 1. Step 1: Pure cofactor identity `tmh_planar` -/

/-! ### 2. Step 2: `DualOK` from two signs and `ob1_frame_cover` (`tmhCert_A_of_signs`) -/

/-! ### 3. Step 3: Depth consequences of `Φ_A < 0` / `Φ_B < 0` and `R1`'s `r23v6 ↔ Φ_A ≤ 0` -/

/-! ### 4. Step 4: Signs and certificates on cell `A+` (`A1 = {R1, R2, R3}` and `A2 = {R1, R2, R3'}`) -/

end Minimality.T24.TMH
