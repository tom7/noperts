module

public import Minimality.EdgeTiltBD
public import Minimality.EdgeViewLink
public import MathlibSubset
import Mathlib.Topology.GDelta.MetrizableSpace
public import Minimality.ResidueRows
public import Minimality.LexCell
public import Minimality.TailWire
public import Minimality.Type24CornerOpen

@[expose] public section

/-!
# The middle region: definitions and facet signs

Middle = `b3 > 1` (facet B down at `u = x3 - x2`) and `g >= 0` (facet E up / edge-on at `u`).
-/

set_option autoImplicit false

namespace Minimality.MidAssembly

open scoped RealInnerProductSpace Topology
open Finset Filter Topology Minimality Minimality.H21 Minimality.EdgeTilt Minimality.Frame
    Minimality.TailWire Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Corner

/-- `b3 = Y 3 1` in the frame `Y = frameY x 1 0 2 6`. -/
noncomputable def b3 (x : Fin 7 → ℝ³) : ℝ := frameY x 1 0 2 6 3 1

/-- `g = det[Y4 - Y0, Y6 - Y0, Y3 - Y2]`. -/
noncomputable def gdet (x : Fin 7 → ℝ³) : ℝ :=
  (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
    frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
    frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det

/-- Middle shapes: the `CoreRest` domain with `b3 > 1`. -/
def MidShape (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  CoreRestDomain x F s t ∧ 1 < b3 x

/-- Triple tie `T056`: `z0 = z5 = z6` at `u = x3 - x2`. -/
def MidT056 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 5 - x 0, x 3 - x 2⟫ = 0 ∧ ⟪x 6 - x 0, x 3 - x 2⟫ = 0

/-- Acute part of `T056`: angle at 5 or at 6 (`x0-x5-x2`, `x0-x6-x2`) is acute. -/
def MidAcute (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 2 - x 5, x 5 - x 0⟫ < 0 ∨ ⟪x 2 - x 6, x 6 - x 0⟫ < 0

/-! ### Named open Props (each: a middle shape with the stated special position has an inward motion) -/

/-- The seam `g = 0`: facet E is edge-on at `u = x3 - x2`. -/
def MidG0Open : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → gdet x = 0 → HasInwardMotion (univ.image x)

/-- `T056` with both angles `x0-x5-x2`, `x0-x6-x2` non-acute.
`midT056ObtuseOpen` proves it; the F-level form is
`(F) (hs ht hx3) (hB : <N1,x3-x2> < 0) (hE : 0 < <N4,x3-x2>) (hT5 hT6) (hL : not acute) : HasInwardMotion`. -/
def MidT056ObtuseOpen : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → 0 < gdet x → MidT056 x → ¬ MidAcute x → HasInwardMotion (univ.image x)

/-! ### Facet-sign wiring -/

theorem mid_hB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hb : 1 < b3 x) :
    ⟪F.N 1, x 3 - x 2⟫ < 0 := by
  have h := (facB_iff F).mpr hb
  have : x 3 - x 2 = -(x 2 - x 3) := by abel
  rw [this, inner_neg_right]; exact neg_lt_zero.mpr h

theorem mid_hE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hg : 0 < gdet x) :
    0 < ⟪F.N 4, x 3 - x 2⟫ := by
  have hne : ⟪F.N 4, x 2 - x 3⟫ ≠ 0 := fun h =>
    hg.ne' ((facE_eq_zero_iff F).mp h)
  have hnp : ¬ 0 < ⟪F.N 4, x 2 - x 3⟫ := fun h =>
    absurd ((facE_iff F).mp h) (not_lt.mpr hg.le)
  have hlt : ⟪F.N 4, x 2 - x 3⟫ < 0 := lt_of_le_of_ne (not_lt.mp hnp) hne
  have : x 3 - x 2 = -(x 2 - x 3) := by abel
  rw [this, inner_neg_right]; exact neg_pos.mpr hlt

theorem mid_hE0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hg : gdet x = 0) :
    ⟪F.N 4, x 3 - x 2⟫ = 0 := by
  have h := (facE_eq_zero_iff F).mpr hg
  have : x 3 - x 2 = -(x 2 - x 3) := by abel
  rw [this, inner_neg_right, h, neg_zero]

/-! ### The assembly -/

end Minimality.MidAssembly
