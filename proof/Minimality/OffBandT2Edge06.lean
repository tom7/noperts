module

public import Minimality.Type24ViewCell

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell

namespace Minimality.OffBandT2Edge06

variable {x : Fin 7 → ℝ³}

/-- Edge-06 lex view `(x6 - x0, x3 - x0, x4 - x0)`. -/
def levE06 : Fin 3 → Lev := ![.pair 6 0, .pair 3 0, .pair 4 0]

/-- Facet 6 (235) is down along `x6 - x0` iff `f6 x6 < f6 x0`. -/
theorem e06_f6 (F : S0xFac 9 s0x_S24 x) (h : F.f 6 (x 6) < F.f 6 (x 0)) :
    ⟪F.N 6, (levE06 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ < 0 := by
  have := F.inner_sub 6 6 0
  simp only [levE06, Matrix.cons_val_zero, Lev.vec]
  rw [this]; linarith

/-- Strict, `z3 < z2` at level 0 (no condition between 3 and 4, so ties `z3 = z4` are covered at
any level-1 order).  `z_i = ⟪x i, x 6 - x 0⟫`. -/
theorem lexAny_of_e06 (F : S0xFac 9 s0x_S24 x) (hf : F.f 6 (x 6) < F.f 6 (x 0))
    (h21 : ⟪x 2, x 6 - x 0⟫ < ⟪x 1, x 6 - x 0⟫) (h32 : ⟪x 3, x 6 - x 0⟫ < ⟪x 2, x 6 - x 0⟫)
    (h46 : ⟪x 4, x 6 - x 0⟫ < ⟪x 6, x 6 - x 0⟫) : Gen.LexAny F :=
  lexAny_of_cells F levE06 ![0, 0, 0] [[[(6, 0, .neg)]]] (e06_f6 F hf)
    [[(2, 1, 0, .neg)], [(3, 2, 0, .neg)], [(4, 6, 0, .neg)]] ⟨h21, h32, h46⟩ [] trivial [] trivial
    (by decide)

/-- Strict, `z3 < z4` at level 0 (no condition between 3 and 2). -/
theorem lexAny_of_e06_lt (F : S0xFac 9 s0x_S24 x) (hf : F.f 6 (x 6) < F.f 6 (x 0))
    (h21 : ⟪x 2, x 6 - x 0⟫ < ⟪x 1, x 6 - x 0⟫) (h34 : ⟪x 3, x 6 - x 0⟫ < ⟪x 4, x 6 - x 0⟫)
    (h46 : ⟪x 4, x 6 - x 0⟫ < ⟪x 6, x 6 - x 0⟫) : Gen.LexAny F :=
  lexAny_of_cells F levE06 ![0, 0, 0] [[[(6, 0, .neg)]]] (e06_f6 F hf)
    [[(2, 1, 0, .neg)], [(3, 4, 0, .neg)], [(4, 6, 0, .neg)]] ⟨h21, h34, h46⟩ [] trivial [] trivial
    (by decide)

/-- Tie `z3 = z4` broken at level 1 with `z3 < z4` (`⟪x3, x3 - x0⟫ < ⟪x4, x3 - x0⟫`). -/
theorem lexAny_of_e06_tie (F : S0xFac 9 s0x_S24 x) (hf : F.f 6 (x 6) < F.f 6 (x 0))
    (h21 : ⟪x 2, x 6 - x 0⟫ < ⟪x 1, x 6 - x 0⟫) (h34 : ⟪x 3, x 6 - x 0⟫ = ⟪x 4, x 6 - x 0⟫)
    (h34' : ⟪x 3, x 3 - x 0⟫ < ⟪x 4, x 3 - x 0⟫)
    (h46 : ⟪x 4, x 6 - x 0⟫ < ⟪x 6, x 6 - x 0⟫) : Gen.LexAny F :=
  lexAny_of_cells F levE06 ![0, 0, 0] [[[(6, 0, .neg)]]] (e06_f6 F hf)
    [[(2, 1, 0, .neg)], [(3, 4, 0, .zero)], [(3, 4, 1, .neg)], [(4, 6, 0, .neg)]]
    ⟨h21, h34, h34', h46⟩ [] trivial [] trivial (by decide)

/-- Combined: `z3 < z4`, or a level-0 tie broken at level 1 in favour of `z3 < z4`. -/
theorem lexAny_of_e06_le (F : S0xFac 9 s0x_S24 x) (hf : F.f 6 (x 6) < F.f 6 (x 0))
    (h21 : ⟪x 2, x 6 - x 0⟫ < ⟪x 1, x 6 - x 0⟫)
    (h34 : ⟪x 3, x 6 - x 0⟫ < ⟪x 4, x 6 - x 0⟫ ∨
      (⟪x 3, x 6 - x 0⟫ = ⟪x 4, x 6 - x 0⟫ ∧ ⟪x 3, x 3 - x 0⟫ < ⟪x 4, x 3 - x 0⟫))
    (h46 : ⟪x 4, x 6 - x 0⟫ < ⟪x 6, x 6 - x 0⟫) : Gen.LexAny F := by
  rcases h34 with h | ⟨h, h'⟩
  · exact lexAny_of_e06_lt F hf h21 h h46
  · exact lexAny_of_e06_tie F hf h21 h h' h46

/-- The REPORT655 letters verbatim: `h6 > h1 > h2 > h3`, `h4 < h6`, and `h4 ≤ h3` anywhere
(`h3 > h4`, or a tie at any level-1 order).  Follows from `lexAny_of_e06`. -/
theorem lexAny_of_e06_spec (F : S0xFac 9 s0x_S24 x) (hf : F.f 6 (x 6) < F.f 6 (x 0))
    (h21 : ⟪x 2, x 6 - x 0⟫ < ⟪x 1, x 6 - x 0⟫) (h32 : ⟪x 3, x 6 - x 0⟫ < ⟪x 2, x 6 - x 0⟫)
    (h46 : ⟪x 4, x 6 - x 0⟫ < ⟪x 6, x 6 - x 0⟫) : Gen.LexAny F :=
  lexAny_of_e06 F hf h21 h32 h46

/-- Non-vacuity of the pure letter facts (real numbers `h6 > h1 > h2 > h3 = h4`). -/
example : ∃ h1 h2 h3 h4 h6 : ℝ, h2 < h1 ∧ h3 < h2 ∧ h4 < h6 ∧ h1 < h6 ∧ h3 = h4 :=
  ⟨2, 1, 0, 0, 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

end Minimality.OffBandT2Edge06
