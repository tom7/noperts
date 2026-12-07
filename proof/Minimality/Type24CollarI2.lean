/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24CollarI1T

@[expose] public section

/-!
# Collar i = 2, cell `a3 > 1`: closing identity (OB1-LEVEL-WALLS sec. 21)

Points relative to an origin `O` (= x0): `x6 = O + w`, `x3 = O + n`, `x2 = O + m + a3 w`, where `m` is the
plane-0345 part of `x2 - x0` (`m = a1 (x4 - x0) + a2 (x5 - x0)`).  `Y = O - m / (a3 - 1)` is where line `x6 x2`
meets plane 0345, `C2 = O + (n - m) / a3` where the parallel to `x2 - x3` through `x6` meets it.
`collar_i2_closing_identity`: for every symmetric `G`,
`<x6 - x2, x3 - x2> = a3 (a3 - 1) |x6 - C2|^2 + (a3 - 1) <x6 - C2, x3 - Y>`.
`collar_i2_a3gt1`: with the class row `<x6 - x2, x3 - x2> <= 0` (row L1 note 2), `a3 > 1`, `|x6 - C2|^2 >= 0` and
`hA2 : 0 < <x6 - C2, x3 - Y>` (Claim A2, carried) one gets `False`.  `collar_i2_a3gt1_T` bridges to the tree
frame `frameY x 1 0 2 6` with `hA2` packaged as `CollarA2 x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.CollarI2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarI1
  Minimality.T24.CollarI1T

/-- `Y`: line `x6 x2` meets plane 0345 (`O` = x0, `m` = plane part of `x2 - x0`). -/
noncomputable def collarYpt (O m : Fin 3 → ℝ) (a3 : ℝ) : Fin 3 → ℝ := O - (1 / (a3 - 1)) • m

/-- `C2`: the parallel to `x2 - x3` through `x6` meets plane 0345. -/
noncomputable def collarC2pt (O m n : Fin 3 → ℝ) (a3 : ℝ) : Fin 3 → ℝ := O + (1 / a3) • (n - m)

/-- (1) closing identity, explicit points, every symmetric `G`. -/
theorem collar_i2_closing_identity (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a)
    (O m n w : Fin 3 → ℝ) (a3 : ℝ) (h0 : a3 ≠ 0) (h1 : a3 - 1 ≠ 0) :
    ipG G ((O + w) - (O + m + a3 • w)) ((O + n) - (O + m + a3 • w)) =
      a3 * (a3 - 1) * ipG G ((O + w) - collarC2pt O m n a3) ((O + w) - collarC2pt O m n a3)
      + (a3 - 1) * ipG G ((O + w) - collarC2pt O m n a3) ((O + n) - collarYpt O m a3) := by
  have h10 := hs 1 0; have h20 := hs 2 0; have h21 := hs 2 1
  simp only [ipG, collarC2pt, collarYpt, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [h10, h20, h21]
  field_simp
  ring

/-- (2) with points given by equations (used by the bridge). -/
theorem collar_i2_a3gt1_pts (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a)
    (O m n w P2 P3 P6 : Fin 3 → ℝ) (a3 : ℝ) (ha3 : 1 < a3)
    (e2 : P2 = O + m + a3 • w) (e3 : P3 = O + n) (e6 : P6 = O + w)
    (hq : 0 ≤ ipG G (P6 - collarC2pt O m n a3) (P6 - collarC2pt O m n a3))
    (hL : ipG G (P6 - P2) (P3 - P2) ≤ 0)
    (hA2 : 0 < ipG G (P6 - collarC2pt O m n a3) (P3 - collarYpt O m a3)) : False := by
  subst e2 e3 e6
  have hid := collar_i2_closing_identity G hs O m n w a3 (by linarith) (by linarith)
  have h1 : 0 < a3 - 1 := by linarith
  have : 0 ≤ a3 * (a3 - 1) * ipG G ((O + w) - collarC2pt O m n a3) ((O + w) - collarC2pt O m n a3) :=
    mul_nonneg (by positivity) hq
  nlinarith [mul_pos h1 hA2]

/-- (2) **Collar i = 2, cell a3 > 1** (explicit points; `hA2` = Claim A2 carried). -/
theorem collar_i2_a3gt1 (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a)
    (O m n w : Fin 3 → ℝ) (a3 : ℝ) (ha3 : 1 < a3)
    (hq : 0 ≤ ipG G ((O + w) - collarC2pt O m n a3) ((O + w) - collarC2pt O m n a3))
    (hL : ipG G ((O + w) - (O + m + a3 • w)) ((O + n) - (O + m + a3 • w)) ≤ 0)
    (hA2 : 0 < ipG G ((O + w) - collarC2pt O m n a3) ((O + n) - collarYpt O m a3)) : False :=
  collar_i2_a3gt1_pts G hs O m n w _ _ _ a3 ha3 rfl rfl rfl hq hL hA2

/-- Claim A2 on the tree frame (carried): `<x6 - C2, x3 - Y>_G > 0` for `a3 > 1`, where `x2 - x0 = a1 (x4 - x0)
+ a2 (x5 - x0) + a3 (x6 - x0)`.  (A later file discharges it from the rows G, FD, J, K46.) -/
def CollarA2 (x : Fin 7 → ℝ³) : Prop :=
  ∀ a1 a2 a3 : ℝ, 1 < a3 →
    frameY x 1 0 2 6 2 = frameY x 1 0 2 6 0 + (a1 • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0)
      + a2 • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0)) + a3 • (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0) →
    0 < ipG (frameGram x 1 0 2 6)
      (frameY x 1 0 2 6 6 - collarC2pt (frameY x 1 0 2 6 0)
        (a1 • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) + a2 • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0))
        (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0) a3)
      (frameY x 1 0 2 6 3 - collarYpt (frameY x 1 0 2 6 0)
        (a1 • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) + a2 • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0)) a3)

/-- (3) **Collar i = 2, cell a3 > 1, on the tree frame.**  Class row: L1 note 2 (`<x6 - x2, x3 - x2>`) fails
(`pairG .. <= 0`).  Needs only frame nondegeneracy and Claim A2. -/
theorem collar_i2_a3gt1_T {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (hA : CollarA2 x)
    (a1 a2 a3 : ℝ) (ha3 : 1 < a3)
    (hx2 : frameY x 1 0 2 6 2 = frameY x 1 0 2 6 0 + (a1 • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0)
      + a2 • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0)) + a3 • (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0))
    (hL : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 2 0) ≤ 0) : False := by
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a := frameGram_symm x 1 0 2 6
  have eL : rowL1_note x 1 0 2 6 2 0 =
      symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) := rfl
  rw [eL, pairG_symOuter_eq _ hsy] at hL
  have hquad : ∀ w : Fin 3 → ℝ, 0 ≤ ipG (frameGram x 1 0 2 6) w w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [ipG]
    · exact (frameGram_quad x 1 0 2 6 hE w hw).le
  have hA2 := hA a1 a2 a3 ha3 hx2
  refine collar_i2_a3gt1_pts (frameGram x 1 0 2 6) hsy (frameY x 1 0 2 6 0)
    (a1 • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) + a2 • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0))
    (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0)
    (frameY x 1 0 2 6 2) (frameY x 1 0 2 6 3) (frameY x 1 0 2 6 6) a3 ha3 hx2 (by abel) (by abel)
    (hquad _) hL hA2

end Minimality.T24.CollarI2
