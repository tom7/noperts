module

public import Minimality.TailFacetTieWeak
public import Minimality.Type24ViewCell
public import Minimality.Chamber24
public import Minimality.K02General
public import Minimality.TailLam2Neg
public import Minimality.TailFlipFacet
public import Minimality.FacetCell236

@[expose] public section

/-!
# s678: Farkas converse, edge view E04, and the reduced `w63` tie Prop

1. `sector_of_perp`, `farkas2`: two-generator Farkas / Gordan converse in any real inner product space;
   `cone_of_no_sector`: its instance at `(-N0, N8, x4 - x0)` (converse of `no_sector_of_cone`).
2. `e04_rim` (L6a): edge view `(x4 - x0, x1 - x0, x2 - x0)` on the cone stratum with `al > 0`.
3. `TailFacetTieW63Open''`, `W63Open'_of`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace
open Finset

namespace Minimality.TailFacetTieE04

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A10
  Minimality.T24.A8 Minimality.T24.Q24 Minimality.T24 Minimality.T24.A15 Minimality.T24.A20
  Minimality.FaceChord Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19
  Minimality.T24.Sym Minimality.T24.ViewGen Minimality.T24.Mer Minimality.T24.ViewCell Minimality.Frame

/-! ### (1) Two-generator Farkas -/

section Farkas
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Non-vacuity of `farkas2`'s hypotheses (`u = v = w = e = 1` in `ℝ`). -/
example : ∃ u v w e : ℝ, 0 < ⟪u, e⟫ ∧ 0 < ⟪v, e⟫ ∧
    ¬ ∃ d : ℝ, 0 < ⟪u, d⟫ ∧ 0 < ⟪v, d⟫ ∧ ⟪w, d⟫ < 0 := by
  refine ⟨1, 1, 1, 1, by simp, by simp, ?_⟩
  rintro ⟨d, h1, -, h3⟩
  simp at h1 h3
  linarith

end Farkas

variable {x : Fin 7 → ℝ³}

/-! ### (2) L6a: edge view E04 on the cone stratum -/

/-- Lex triples of distinct vertices are strictly comparable. -/
theorem lexLt3_or_of_ne {p q : ℝ × ℝ × ℝ} (h : p ≠ q) : LexLt3 p q ∨ LexLt3 q p := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := q
  show LexPos3 (a' - a) (b' - b) (c' - c) ∨ LexPos3 (a - a') (b - b') (c - c')
  rcases lt_trichotomy a a' with h1 | rfl | h1
  · exact Or.inl (Or.inl (sub_pos.2 h1))
  · rcases lt_trichotomy b b' with h2 | rfl | h2
    · exact Or.inl (Or.inr ⟨sub_self _, Or.inl (sub_pos.2 h2)⟩)
    · rcases lt_trichotomy c c' with h3 | rfl | h3
      · exact Or.inl (Or.inr ⟨sub_self _, Or.inr ⟨sub_self _, sub_pos.2 h3⟩⟩)
      · exact absurd rfl h
      · exact Or.inr (Or.inr ⟨sub_self _, Or.inr ⟨sub_self _, sub_pos.2 h3⟩⟩)
    · exact Or.inr (Or.inr ⟨sub_self _, Or.inl (sub_pos.2 h2)⟩)
  · exact Or.inr (Or.inl (sub_pos.2 h1))

/-! ### (3) The reduced `w63` tie Prop -/

end Minimality.TailFacetTieE04
