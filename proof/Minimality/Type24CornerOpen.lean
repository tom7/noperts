/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24ChamberAssembly
public import Minimality.GLTLeaf
public import Minimality.RCell24

@[expose] public section

/-!
# `CoreRest` from `CornerOpen` and `T3Open` (`Type24CornerOpen`)

Sharpens the single open predicate `Minimality.T24.ChamberAssembly.CoreRest` into two named
open conditions matching the numerical / census picture:

1. **`CornerFree x` / `CornerOpen`:**
   When `frameGram x 1 0 2 6` is non-diagonal (`¬ DiagGram x`), some edge-lex view along one of
   the 8 corner edges at `x 0` (`02, 04, 05, 06`) or `x 3` (`32, 34, 35, 36`) is first-order free
   via `FrameMotionRows.FrameLexTiltCert` (quantifying over frame-coordinate tilts `(v₁, v₂)` and
   rigid-motion parameters `(σ, τ)`).

2. **`T3Open`:**
   On the `T3` face (`DiagGram x`, i.e. `frameGram x 1 0 2 6` diagonal), `RCell.SplitAny24 F`
   (`Gen.SplitAny F`) holds.

3. **Main theorem (`coreRest_of_corner_t3`, `open24Rupert_of_corner_t3`):**
   `CornerOpen → T3Open → ChamberAssembly.CoreRest` (and hence `Open24Rupert`), with zero `sorry`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.T24.Corner

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.Frame Minimality.CoverOB1
  Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Kenobi Minimality.FrameMotionRows Minimality.T24.ChamberAssembly

/-- The 8 corner-edge index pairs at `x 0` (`02, 04, 05, 06`) and `x 3` (`32, 34, 35, 36`). -/
def cornerEdges : List (Fin 7 × Fin 7) :=
  [(0, 2), (0, 4), (0, 5), (0, 6), (3, 2), (3, 4), (3, 5), (3, 6)]

/-- `DiagGram x`: the frame Gram matrix `frameGram x 1 0 2 6` is diagonal (`T3` face). -/
def DiagGram (x : Fin 7 → ℝ³) : Prop :=
  ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b = 0

/-- `CornerFree x`: some edge-lex view along one of the 8 corner edges `(02, 04, 05, 06, 32, 34,
35, 36)` admits a `FrameLexTiltCert` at all 7 vertices in frame coordinates
`(frameY x 1 0 2 6, frameGram x 1 0 2 6)`. -/
def CornerFree (x : Fin 7 → ℝ³) : Prop :=
  ∃ p ∈ cornerEdges, ∃ v₁ v₂ σ τ : Fin 3 → ℝ, ∀ i : Fin 7,
    FrameLexTiltCert (frameY x 1 0 2 6) (frameGram x 1 0 2 6)
      (frameY x 1 0 2 6 p.2 - frameY x 1 0 2 6 p.1) v₁ v₂ σ τ (frameY x 1 0 2 6 i)

/-- The domain of `ChamberAssembly.CoreRest`. -/
def CoreRestDomain (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  OB1 x ∧ Hole24 x F ∧ ¬ LCTriAny F ∧ ¬ Gen.FreeAny x ∧
  0 < s ∧ 0 < t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
  ¬ CarvedOut x F s t

/-- **Corner open statement (`CornerOpen`):** every `x` in `CoreRest`'s domain with non-diagonal
`frameGram x 1 0 2 6` satisfies `CornerFree x`. -/
def CornerOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ DiagGram x → CornerFree x

/-- **T3-face open statement (`T3Open`):** every `x` in `CoreRest`'s domain with diagonal
`frameGram x 1 0 2 6` satisfies `RCell.SplitAny24 F` (`Gen.SplitAny F`). -/
def T3Open : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → DiagGram x → RCell.SplitAny24 F

/-- **`CoreRest` from `CornerOpen` and `T3Open`.** -/
theorem coreRest_of_corner_t3 (h1 : CornerOpen) (h2 : T3Open) : CoreRest := by
  intro x F hO hH hL hF s t hs ht hx3 hCarved
  have hdom : CoreRestDomain x F s t := ⟨hO, hH, hL, hF, hs, ht, hx3, hCarved⟩
  by_cases hD : DiagGram x
  · exact RCell.splitAny24_isRupert F (h2 x F s t hdom hD)
  · rcases h1 x F s t hdom hD with ⟨p, _, v₁, v₂, σ, τ, hcert⟩
    exact isRupert_of_frameLexTilt_fac24 F
      (frameY x 1 0 2 6 p.2 - frameY x 1 0 2 6 p.1) v₁ v₂ σ τ hcert

/-- **`Open24Rupert` from `CornerOpen` and `T3Open`.** -/
theorem open24Rupert_of_corner_t3 (h1 : CornerOpen) (h2 : T3Open) : Open24Rupert :=
  open24Rupert_of_coreRest (coreRest_of_corner_t3 h1 h2)

/-! ### Satisfiability / Non-vacuity Checks -/

/-- Non-vacuity of the `CoreRest` geometric/chamber hypotheses (`OB1`, `CbarIn`, Lemma-M
`s, t > 0`, `¬ CarvedOut`, and non-degenerate `frameE`) on BOTH a diagonal `frameGram` (`DiagGram`)
and a non-diagonal `OB1` `frameGram` (`¬ DiagGram`). -/
example :
    let Y : Fin 7 → Fin 3 → ℝ :=
      ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![1, 1/2, 3/2], ![1, 1/4, 5/4], ![1, 3/4, 1/4], ![0, 0, 1]]
    let E_diag : Matrix (Fin 3) (Fin 3) ℝ := 1
    let E_nondiag : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, -1/4, 0], ![0, 1, 0], ![0, 0, 1]]
    let x_diag : Fin 7 → ℝ³ := fun i => RimCell.emb E_diag (Y i)
    let x_nondiag : Fin 7 → ℝ³ := fun i => RimCell.emb E_nondiag (Y i)
    let s : ℝ := 8 / 7
    let t : ℝ := 2 / 7
    let ω3 : ℝ := 1
    let ω4 : ℝ := 5
    let ω5 : ℝ := 3
    -- Both have `s, t > 0`, `Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)`, `CbarIn`, `¬ (1 < b3)`
    (0 < s ∧ 0 < t ∧ Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)) ∧
    (0 < ω3 ∧ 0 < ω4 ∧ 0 < ω5 ∧ 0 < ω3 * ω4 * ω5 - ω3 - ω4 - ω5 - 2) ∧
    (¬ 1 < Y 3 1) ∧
    -- `x_diag` satisfies `OB1` and `DiagGram`
    (OB1 x_diag ∧ DiagGram x_diag) ∧
    -- `x_nondiag` satisfies `OB1` and `¬ DiagGram`
    (OB1 x_nondiag ∧ ¬ DiagGram x_nondiag) := by
  intro Y E_diag E_nondiag x_diag x_nondiag s t ω3 ω4 ω5
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num, by norm_num [Y], ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i; fin_cases i <;> norm_num [Y]
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp [x_diag, E_diag, Y, RimCell.emb, inner3]
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp_all [frameGram, x_diag, E_diag, Y, RimCell.emb, inner3]
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp only [x_nondiag, E_nondiag, Y, RimCell.emb, inner3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num
  · intro hD
    have h01 := hD 0 1 (by decide)
    simp only [frameGram, x_nondiag, E_nondiag, Y, RimCell.emb, inner3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h01
    norm_num at h01

end Minimality.T24.Corner

#print axioms Minimality.T24.Corner.coreRest_of_corner_t3
#print axioms Minimality.T24.Corner.open24Rupert_of_corner_t3
