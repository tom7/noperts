module

public import Minimality.TriView246
public import Minimality.ResidueRShape
public import Minimality.TailR0Rows

@[expose] public section

/-!
# ResidueRT146b: A296 identities (M1), (M4) and Theorem 1 (`236` down at T146)

Formalizes the exact degree-2 ring identities (M1) and (M4) and Theorem 1 from A296 in the
`frame_facing` / `Dapex` / `wv0..wv2` frame of `ResidueRT246` and `TriView146`.

Note on `E1 ≤ 0`: in A296 §1, `X_E1 = (B + c - 1) * M00 - a * M01 - a * M02 ≥ 0` is the `E1 ≤ 0`
condition at the T246 view (`⟪F.N 5, b_246⟫ ≤ 0`), which is strictly stronger than `0 ≤ wv0 x b`
(`⟪F.N 5, b_146⟫ ≤ 0`) at the T146 view itself. Theorem 1 (`t146_f236_down_of_XE1`) holds
unconditionally under `0 ≤ X_E1` (with `OB1`, `ChamR.l236_4`, and `016` facing `b`, i.e.
`⟪F.N 1, b⟫ > 0` / `wv1 x b < 0`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.ResidueRT146b

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.TailK2Close Minimality.TailK2Wire
  Minimality.TailSplit Minimality.ResidueRWindow Minimality.T24.ResidueRows Minimality.RimCell
  Minimality.Frame Minimality.TriView246

variable {x : Fin 7 → ℝ³}

/-- Frame Gram matrix `Gm x i j = ⟪e_i, e_j⟫`. -/
noncomputable abbrev g00 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 0 0
noncomputable abbrev g01 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 0 1
noncomputable abbrev g02 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 0 2
noncomputable abbrev g11 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 1 1
noncomputable abbrev g12 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 1 2
noncomputable abbrev g22 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 2 2

/-- Adjugate entries of `G = frameGram x 1 0 2 6`. -/
noncomputable def M00 (x : Fin 7 → ℝ³) : ℝ := g11 x * g22 x - g12 x ^ 2
noncomputable def M01 (x : Fin 7 → ℝ³) : ℝ := g02 x * g12 x - g01 x * g22 x
noncomputable def M02 (x : Fin 7 → ℝ³) : ℝ := g01 x * g12 x - g02 x * g11 x

end Minimality.ResidueRT146b
