module

public import Minimality.MidQuad2
public import Minimality.MidTiltFix
public import Minimality.T056Acute
public import Minimality.MidT056ObtusePlug
public import Minimality.TailWire
public import Minimality.Type24CornerOpen

@[expose] public section

/-!
# The middle region: definitions and named Props

Middle = `b3 > 1` (facet B down at `u = x3 - x2`) and `g >= 0` (facet E up / edge-on at `u`).
Two strata are named Props here: `g = 0` (`MidG0Open`) and the obtuse triple tie (`MidT056ObtuseOpen`, proved
below).  `MidTwoView.middle_rupert_2` closes everything else.
-/

set_option autoImplicit false

namespace Minimality.MidAssembly

open scoped RealInnerProductSpace Topology
open Finset Filter Topology Minimality Minimality.H21 Minimality.EdgeTilt Minimality.Frame
  Minimality.MidQuad Minimality.MidQuad2 Minimality.TailWire Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Corner Minimality.MidTiltFix Minimality.T056Acute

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

/-! ### Named open Props (each: a middle shape with the stated special position is Rupert) -/

/-- The seam `g = 0`: facet E is edge-on at `u = x3 - x2`. -/
def MidG0Open : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → gdet x = 0 → IsRupert (univ.image x)

/-- `T056` with both angles `x0-x5-x2`, `x0-x6-x2` non-acute (t056/REPORT145.md, sections 0 and 4).
Plug-in signature for HT153: exactly this, or the F-level form
`(F) (hs ht hx3) (hB : <N1,x3-x2> < 0) (hE : 0 < <N4,x3-x2>) (hT5 hT6) (hL : not acute) : IsRupert`. -/
def MidT056ObtuseOpen : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → 0 < gdet x → MidT056 x → ¬ MidAcute x → IsRupert (univ.image x)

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

/-- The obtuse triple tie at `g > 0` (Hydrogen HT156). -/
theorem midT056ObtuseOpen : MidT056ObtuseOpen := by
  intro x F s t ⟨hdom, hb⟩ hg hT ha
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hdom
  have hna : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ ∧ 0 ≤ ⟪x 2 - x 6, x 6 - x 0⟫ := by
    dsimp [MidAcute] at ha
    push Not at ha
    exact ha
  exact MidT056ObtusePlug.midT056Obtuse_of_facts F hs ht hx3 hb hg.le hT.1 hT.2 hna.2

/-! ### The assembly -/

end Minimality.MidAssembly
