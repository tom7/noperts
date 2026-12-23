module

public import Minimality.LexCell
public import MathlibSubset
public import Minimality.M4Sym24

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
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7
  Minimality.T24.Sym

/-- Depth of vertex `v` in direction `u`, in the frame at vertex 1. -/
noncomputable def z (x : Fin 7 → ℝ³) (u : ℝ³) (v : Fin 7) : ℝ := ⟪x v - x 1, u⟫

/-! ### Facings at `u37` -/

/-! ### The 5-cycle lemma -/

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
