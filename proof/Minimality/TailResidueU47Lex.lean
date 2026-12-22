module

public import Minimality.TailResidueU47
public import Minimality.OffBandDepths
public import Minimality.TailLamPos

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# S690: the `u47` letter, sharpened (L684a, L684b, L684c)

* L684a `u47_facings_of_tail`: on the tail part of the core-rest domain the facets `012, 025, 235` face away from
  `u47` (identity `phi_id`: `f₄(x₂) f₅(x₃) ⟪N_k, u47⟫ = ⟪N₅, u47⟫ (f_k(x₆) (f₄ x₃ - f₄ x₂) + f_k(x₃) f₄(x₂))` for every
  facet `k ∋ x₂`; `126` faces away by `u47_wall_facts`).
* L684b `u47_rows`: not Rupert + `LamD ≥ 0` give `zu₆ ≤ zu₀` (row `R4`) and `zu₆ ≤ zu₃` (row `R6`), since
  `p • u47 = -f₇(x₁) • ρ₄` in frame coordinates (`u47_frame`, `zu_pr`).
* L684c `alt4_lex`, `u47_lex`: with lex depths `(zu, ⟪x, x₀ - x₆⟫)` the rim `0.6.3.5` is lex-alternating at `u47`
  (from `C0536E` via `segLet_near`, zero-form branch), the `B` alternation dies at the pair `0, 6` by `R4`, so
  `z₆, z₅ <lex z₀, z₃` or one of the double ties `63, 35, 50`.
-/

namespace Minimality.TailResidueU47Lex

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly Minimality.T24
  Minimality.Frame Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.TailWire
  Minimality.CoverOB1 Minimality.TailSplit Minimality.TailK2Wire Minimality.TailK2Close
open Filter Minimality.T24.Cell Minimality.TailLam2Split Minimality.TailR0Cells Minimality.TailResidueU47
  Minimality.T24.Corner Minimality.T24.TailCerts

variable {x : Fin 7 → ℝ³}

/-! ## L684a: the facings of `012, 025, 235` at `u47` -/

/-! ## L684b: the rows `R4`, `R6` at `u47` -/

/-! ## L684c: the lex letter -/

/-- Tie-break depth `⟪x i, x₀ - x₆⟫` (the direction along the `046` wall away from its `236` end). -/
noncomputable def w06 (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ := ⟪x i, x 0 - x 6⟫

/-- Lex order of the depths `(zu, w06)`. -/
def LexLt (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (i j : Fin 7) : Prop :=
  zu x F i < zu x F j ∨ (zu x F i = zu x F j ∧ w06 x i < w06 x j)

macro "sysL_tac" : tactic =>
  `(tactic| (intro j; rcases zmod4_cases' j with hj | hj | hj | hj <;> subst hj <;>
    (try simp only [s680_z01, s680_z12, s680_z23, s680_z30]) <;>
    refine ⟨fun hh => ?_, fun hh => ?_⟩ <;>
    first | exact absurd hh (by decide) | assumption))

/-! ## The narrowed residue Prop -/

end Minimality.TailResidueU47Lex
