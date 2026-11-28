module

public import Minimality.Type24OffOB1IB0

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the B2C clause (ii) needs `t > 1` (job IMPB2)

nopert229 notes/RESMAP-OFFOB1.md section 12 (IMPB2).  Clause (ii) of `B2CLet2` (`t234C < 0`, `Qd ≤ 0`, an acute angle
`0 4 3`, `⟪e4, e5⟫ < 0`) is NOT empty: exact points exist on `T234BrL` inside the frame region of `OpenSpecialR15`
(per-shape exact search in the metric, nopert229 tools/genleaves/runs/impb2); on every sampled point it is closed by
the chain cuts `D02ViewOK` / `D15ViewOK (sym24 F)` already in the residue, but no Lean implication into them is known.

What is proved here is the planar part of the clause.  With `E' = x3 - x4`, heights `h v = ⟪x v, E'⟫` and
`x3 - x0 = s e4 + t e5`, the quad `0 4 3 5` gives the identity
  `(s + t - 1) ⟪x0 - x4, E'⟫ = t (h5 - h4) - |E'|²`,  `|E'|² = h3 - h4`,
so on `T234BrL` (`h4 ≤ h5 ≤ h3`) an acute angle `0 4 3` forces `h4 < h5` and **`t > 1`** (`b2c_ii_t`; the metric enters
only through `h5 ≤ h3`).  `B2CLet3` = `B2CLet2` with these two letters in clause (ii), `b2cLet3_of`, `B2CRes3`,
`Q45ResWR17 = Q45ResWR15 ∧ B2CRes3 F ∧ B2CRes3 (sym24 F)` (`q45ResWR17_of_R15`, no extra hypothesis),
**`OpenSpecialR17`** (`openSpecialR17_iff_R15`), chains `_R17`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IB2

/-- **An acute angle `0 4 3` in the quad needs `t > 1` and `h4 < h5`** (heights along `x3 - x4`): from
`(s + t - 1) (x0 - x4) = t (x5 - x4) + (x4 - x3)`, `(s + t - 1) ⟪x0 - x4, E'⟫ = t (h5 - h4) - (h3 - h4)` with
`0 ≤ h5 - h4 ≤ h3 - h4`.  No facet structure is used. -/
theorem b2c_ii_t {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (h35 : ⟪x 5, x 3 - x 4⟫ ≤ ⟪x 3, x 3 - x 4⟫) (h45 : ⟪x 4, x 3 - x 4⟫ ≤ ⟪x 5, x 3 - x 4⟫)
    (h : 0 < ⟪x 0 - x 4, x 3 - x 4⟫) : 1 < t ∧ ⟪x 4, x 3 - x 4⟫ < ⟪x 5, x 3 - x 4⟫ := by
  have hw : (s + t - 1) • (x 0 - x 4) = t • (x 5 - x 4) + (x 4 - x 3) := by
    have h3 : x 3 = x 0 + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hd]; abel
    rw [h3]; module
  have hwE := congrArg (fun z => ⟪z, x 3 - x 4⟫) hw
  simp only [real_inner_smul_left, inner_add_left, inner_sub_left] at hwE
  have hE : ⟪x 0 - x 4, x 3 - x 4⟫ = ⟪x 0, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ := inner_sub_left _ _ _
  rw [hE] at h
  constructor <;> nlinarith

/-- `B2CLet2` with the planar letters of clause (ii) (`b2c_ii_t`): an acute angle `0 4 3` comes with `h4 < h5` and
`t > 1`. -/
def B2CLet3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  B2CLet2 F ∧ (0 < ⟪x 0 - x 4, x 3 - x 4⟫ → ⟪x 4, x 3 - x 4⟫ < ⟪x 5, x 3 - x 4⟫ ∧
    ∃ s t : ℝ, 1 < s ∧ 1 < t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))

/-- **`B2CLet2 ⊆ B2CLet3` on the branch** (`b2c_ii_t`). -/
theorem b2cLet3_of (F : S0xFac 9 s0x_S24 x) (hB : T234BrL F) (h : B2CLet2 F) : B2CLet3 F := by
  refine ⟨h, fun ha => ?_⟩
  obtain ⟨⟨⟨s, t, hs, ht, hd, -, -, -⟩, -, h35⟩, h45⟩ := hB
  obtain ⟨ht1, h45s⟩ := b2c_ii_t hd hs ht h35 h45 ha
  exact ⟨h45s, s, t, hs, ht1, hd⟩

/-- The branch letters after IMPB2: on `T234BrL` the point is in `B2CLet3`. -/
def B2CRes3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := T234BrL F → B2CLet3 F

/-- `Q45ResWR15` with the narrowed branch letters `B2CRes3` (main and mirror). -/
def Q45ResWR17 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR15 F ∧ B2CRes3 F ∧ B2CRes3 (Sym.sym24 F)

/-- **`Q45ResWR15 ⊆ Q45ResWR17`** (no extra hypothesis). -/
theorem q45ResWR17_of_R15 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWR15 F) : Q45ResWR17 F :=
  ⟨h, fun hB => b2cLet3_of F hB (h.2.1 hB), fun hB => b2cLet3_of (Sym.sym24 F) hB (h.2.2 hB)⟩

/-- [OPEN] **The special piece after IMPB2 on the B2 lineage, Rupert form**: `OpenSpecialR15` with `Q45ResWR17` in
place of `Q45ResWR15` (equivalent to it: `openSpecialR17_iff_R15`). -/
def OpenSpecialR17 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR17 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR17 ↔ OpenSpecialR15`. -/
theorem openSpecialR17_iff_R15 : OpenSpecialR17 ↔ OpenSpecialR15 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR17_of_R15 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] Generic + special (B2 lineage after IMPB2) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R17 (h1 : OpenOB1) (h2 : OpenSpecialR17) : Open24Rupert :=
  open24Rupert_of_split_R15 h1 (openSpecialR17_iff_R15.1 h2)

end IB2

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR17` (IMPB2). -/
theorem open24Rupert_of_cellCoverEmpty28_R17 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR17) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R15 hN (OSpec.openSpecialR17_iff_R15.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR17`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R17 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR17) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R15 hN (OSpec.openSpecialR17_iff_R15.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR17`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R17 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR17) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R15 hN (OSpec.openSpecialR17_iff_R15.1 hS)

end Minimality.T24.Cell
