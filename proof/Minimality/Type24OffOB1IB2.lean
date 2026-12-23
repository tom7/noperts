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
private theorem b2c_ii_t {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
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
private theorem b2cLet3_of (F : S0xFac 9 s0x_S24 x) (hB : T234BrL F) (h : B2CLet2 F) : B2CLet3 F := by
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

end IB2

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

end Minimality.T24.Cell
