module

public import Minimality.SeamRowC05264

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-!
# S225 on the seam residue (`SeamRowC05264S`)

Derives `hE46v5` (`0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4`) from `Facts Y s t`, `g = 0`
(or `g ≤ 0`), and `hM0 : 0 ≤ MM Y`, and provides `s225_of_seam` as a corollary of
`SeamRowC05264.s225_of_not_rupert`.

Also records three exact rational obstruction points (`obstruction_1`, `obstruction_2`,
`obstruction_3`) satisfying all shape hypotheses (`Facts Y s t`, `g = 0`, `1 < Y 5 0`, `1 < Y 3 1`,
`not S2`, and `CbarIn`: `0 < ω₃`, `0 < ω₄`, `0 < ω₅`, `0 ≤ Δ₂₄`), showing that none of the
remaining eight cell literals (`hdp`, `htdp`, `hE50v1`, `hE50v6`, `hE04v1`, `hE04v6`, `hE46v1`,
`hE46v3`) is implied by the shape hypotheses alone.
-/

namespace Minimality.SeamRowC05264S

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE
  Minimality.SeamRowC05264

/-- `hE46v5` follows from `Facts Y s t`, `g ≤ 0`, and `0 ≤ MM Y` via the identity
`t * ((a - d) * d5 + d * F4) = t * p * MM + d * ((s + t - 1) * (-g) + d4)`. -/
theorem hE46v5_of_seam {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≤ 0)
    (hM0 : 0 ≤ MM Y) :
    0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4 := by
  have e := e3 H
  have hid : t * ((Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) =
      t * Y 3 0 * MM Y + Y 5 0 * ((s + t - 1) *
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by
    simp only [FF, DD, MM, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6,
      e.1, e.2.1, e.2.2]
    ring
  have h1 : 0 ≤ t * Y 3 0 * MM Y :=
    mul_nonneg (mul_nonneg H.ht.le H.p30.le) hM0
  have h2 : 0 < Y 5 0 * ((s + t - 1) *
      (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) :=
    mul_pos H.p50 (add_pos_of_nonneg_of_pos
      (mul_nonneg H.hst.le (neg_nonneg.mpr hg)) H.d4)
  exact (mul_pos_iff_of_pos_left H.ht).mp (by rw [hid]; linarith)

/-- Seam corollary of `SeamRowC05264.s225_of_not_rupert` with `hE46v5` discharged. -/
theorem s225_of_seam {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det = 0)
    (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hS1 : -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ≤
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det)
    (hM0 : 0 ≤ MM Y)
    (hM1 : MM Y ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS Y) ⬝ᵥ rhoS Y :=
  s225_of_not_rupert H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3
    (hE46v5_of_seam H hg.le hM0) hS1 hM0 hM1 E hE hnot

/-- Seam shape predicate in frame coordinates `Y`: `Facts Y s t`, `g = 0`, `1 < d`, `1 < q`,
`not S2`, and `CbarIn` (`0 < ω₃`, `0 < ω₄`, `0 < ω₅`, `0 ≤ Δ₂₄`). -/
def SeamShape (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Prop :=
  Facts Y s t ∧
  (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det = 0 ∧
  1 < Y 5 0 ∧ 1 < Y 3 1 ∧
  ¬ (Y 3 0 ≤ Y 4 0 ∧ Y 4 1 ≤ Y 3 1 ∧ Y 4 2 ≤ Y 3 2 ∧ (Y 3 0 < Y 4 0 ∨ Y 4 2 < Y 3 2)) ∧
  0 < (Y 3 1 + Y 3 2 - 1) / Y 3 0 ∧
  0 < (Y 4 0 + Y 4 2 - 1) / Y 4 1 ∧
  0 < (Y 5 0 + Y 5 1 - 1) / Y 5 2 ∧
  0 ≤ ((Y 3 1 + Y 3 2 - 1) / Y 3 0) * ((Y 4 0 + Y 4 2 - 1) / Y 4 1) *
        ((Y 5 0 + Y 5 1 - 1) / Y 5 2) -
      (Y 3 1 + Y 3 2 - 1) / Y 3 0 - (Y 4 0 + Y 4 2 - 1) / Y 4 1 -
      (Y 5 0 + Y 5 1 - 1) / Y 5 2 - 2

/-- Obstruction 1: exact `SeamShape` point violating `hdp`, `htdp`, `hE04v1`, and `hE04v6`. -/
theorem obstruction_1 :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), SeamShape Y s t ∧
      ¬ (Y 3 0 < Y 5 0) ∧
      ¬ (Y 3 0 < t * Y 5 0) ∧
      ¬ (0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1)) ∧
      ¬ (0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y) := by
  let Y : Fin 7 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![3/2, 9/4, 1], ![1, 1/2, 1], ![3/2, 2, 1/2], ![0, 0, 1]]
  refine ⟨Y, 1/2, 1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> norm_num [Y]
    all_goals norm_num [Y, Matrix.det_fin_three]
  all_goals norm_num [Y, FF, DD, Matrix.det_fin_three]

/-- Obstruction 2: exact `SeamShape` point violating `hdp`, `hE50v1`, `hE50v6`, and `hE46v3`. -/
theorem obstruction_2 :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), SeamShape Y s t ∧
      ¬ (Y 3 0 < Y 5 0) ∧
      ¬ (0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1) ∧
      ¬ (0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y) ∧
      ¬ (0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4) := by
  let Y : Fin 7 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![11/4, 13/4, 29/32], ![3/2, 1/2, 5/16], ![2, 2, 1/2], ![0, 0, 1]]
  refine ⟨Y, 1/2, 3/2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> norm_num [Y]
    all_goals norm_num [Y, Matrix.det_fin_three]
  all_goals norm_num [Y, FF, DD, Matrix.det_fin_three]

/-- Obstruction 3: exact `SeamShape` point violating `htdp`, `hE04v1`, `hE04v6`, and `hE46v1`. -/
theorem obstruction_3 :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), SeamShape Y s t ∧
      ¬ (Y 3 0 < t * Y 5 0) ∧
      ¬ (0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1)) ∧
      ¬ (0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y) ∧
      ¬ (0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0))) := by
  let Y : Fin 7 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![15/16, 13/8, 25/32], ![1/2, 1/4, 19/16], ![5/4, 2, 1/4], ![0, 0, 1]]
  refine ⟨Y, 1/2, 3/4, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> norm_num [Y]
    all_goals norm_num [Y, Matrix.det_fin_three]
  all_goals norm_num [Y, FF, DD, Matrix.det_fin_three]

end Minimality.SeamRowC05264S
