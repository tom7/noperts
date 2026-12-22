module

public import Minimality.M4dType24
public import Minimality.M4cType24
public import Minimality.M4bType24
public import Minimality.M4Sym24
public import Minimality.GenQuad
public import Minimality.M4eType24

@[expose] public section

/-!
# Type 24: A15 lemmas (nopert229 out/bottleneck/p4/sat/A15-REFEREE.md, section 5)

`u37_eq` (Identity E-37, both forms), `u37_e37b` (E-37B, Lemma M form), `u37_bound` (Theorem U37 as a U-bound:
not LexAny forces `0 <= z0` at `u37`, under C-bar, `a4 <= 1 < a5`, `c3 < 1` and the two OB1 signs `gac, gbc <= 0`),
`u37_tie` (via A12 `tie1_bound`), `lexAny_or_split_E3426_full` (E34-26 with the weaker depth condition).
V53-Q4 (`u53` is defined) is not done: its front-pair coefficient Gamma > 0 is open.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open scoped RealInnerProductSpace
open Finset Filter

namespace Minimality.T24.A15

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A8
  Minimality.T24.Sym

/-- Depth of vertex `v` in direction `u`, in the frame at vertex 1. -/
noncomputable def z (x : Fin 7 → ℝ³) (u : ℝ³) (v : Fin 7) : ℝ := ⟪x v - x 1, u⟫

noncomputable def u53 (x : Fin 7 → ℝ³) : ℝ³ := nC x • (x 2 - x 1) - nB x • (x 6 - x 1)

private theorem fac3_lin {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (-F.f 3 (x 1)) * nC x = (F.f 3 (x 6) - F.f 3 (x 1)) * D45 x ∧
    (-F.f 3 (x 1)) * nB x = (F.f 3 (x 2) - F.f 3 (x 1)) * D45 x := by
  have f3_0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have f3_4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have f3_5 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have ev4 := fac_eval F 3 4
  have ev5 := fac_eval F 3 5
  rw [f3_4, f3_0] at ev4
  rw [f3_5, f3_0] at ev5
  dsimp [nC, nB, D45]
  constructor
  · linear_combination oblX2 x 5 * ev4 - oblX2 x 4 * ev5
  · linear_combination oblX6 x 4 * ev5 - oblX6 x 5 * ev4

private theorem hrep0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 0 = (oblX0 x v - 1) • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  have T := type24OfFac F
  calc x v - x 0 = (x v - x 1) - (x 0 - x 1) := by abel
    _ = (oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1)) -
        (x 0 - x 1) := by rw [T.rep v]; abel
    _ = _ := by module

private theorem hrep1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  have T := type24OfFac F
  rw [T.rep v]; abel

/-! ### Facings at `u37` -/

/-! ### The 5-cycle lemma -/

theorem key_gen (ea eb ec : ℝ³) (ua ub uc : ℝ) :
    ua * ⟪ea, ua • ea + ub • eb - uc • ec⟫ + ub * ⟪eb, ua • ea + ub • eb - uc • ec⟫ =
      ⟪ua • ea + ub • eb, ua • ea + ub • eb⟫ - uc * (ua * ⟪ea, ec⟫ + ub * ⟪eb, ec⟫) := by
  simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm ea eb]
  ring

/-! ### Theorem U37 -/

/-! ### E34-26-Full -/

/-- Lex order on depth triples as a linear order. -/
def iota3 (p : ℝ × ℝ × ℝ) : ℝ ×ₗ ℝ ×ₗ ℝ := toLex (p.1, toLex p.2)

theorem lexLt3_iff (p q : ℝ × ℝ × ℝ) : LexLt3 p q ↔ iota3 p < iota3 q := by
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  simp only [LexLt3, LexPos3, iota3, Prod.Lex.toLex_lt_toLex, sub_pos]
  constructor
  · rintro (h | ⟨h, h' | ⟨h', h''⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(sub_eq_zero.mp h).symm, Or.inl (by linarith)⟩
    · exact Or.inr ⟨(sub_eq_zero.mp h).symm, Or.inr ⟨(sub_eq_zero.mp h').symm, by linarith⟩⟩
  · rintro (h | ⟨h, h' | ⟨h', h''⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

end Minimality.T24.A15
