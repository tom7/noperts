module

public import MathlibSubset
public import Minimality.Type24OffOB1DW9

/-!
# Type 24 off-`OB1`: identities of the corner piece `R25bb` behind the zero letters of `OffsA` / `OffsB` (job OFFBB)

nopert229 notes/RESMAP-OFFOB1.md section OFFBB.

`R25bb` (`Type24OffOB1All4.lean`, `J64GL3`) is the double right-angle double tie: `x 6 - x 4` and `x 2 - x 5` are
both normal to the plane of `0 3 4 5` (`offv_bb_par`), with right angles `0 4 3` and `0 5 3`.  So the four facets
`025 046 235 346` are vertical (they contain a vertical edge or are spanned by a quad edge and the normal), and
`046 ⊥ 346`, `025 ⊥ 235`.

The classes `OffsA` / `OffsB` (`Type24OffOB1All9.lean`) carry equality letters, found on `R25bb` samples only:
`⟪N046, w1⟫ = 0` with `3 ~ 4` along `w1 = (x0 - x5) + (x2 - x6)`, and `⟪N025, w2⟫ = 0` with `3 ~ 5` along
`w2 = (x0 - x2) + (x6 - x4)`.  They are identities of the piece: `w1 = (x 0 - x 4) + r (x 6 - x 4)` lies in the
vertical plane of `046` and is normal to `x 3 - x 4` (right angle at `4`); `w2 = (x 0 - x 5) - r (x 6 - x 4)` lies in
the plane of `025` and is normal to `x 3 - x 5` (right angle at `5`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section OFFBB

/-- On the `64` tie the vertical `x 6 - x 4` is normal to every quad difference from `4` and `5`
(`x 3 - x 0 = s e4 + t e5`, `lemmaM_quad_decomp`). -/
theorem offbb_vert (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) :
    ⟪x 3 - x 4, x 6 - x 4⟫ = 0 ∧ ⟪x 3 - x 5, x 6 - x 4⟫ = 0 := by
  obtain ⟨s, t, -, -, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have h34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec]; module
  have h35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hdec]; module
  rw [real_inner_comm] at h4 h5
  constructor
  · rw [h34, inner_add_left, real_inner_smul_left, real_inner_smul_left, h4, h5]; ring
  · rw [h35, inner_add_left, real_inner_smul_left, real_inner_smul_left, h4, h5]; ring

end OFFBB

end Minimality.T24.OSpec
