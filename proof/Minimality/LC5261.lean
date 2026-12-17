module

public import Minimality.FootView126

/-!
# LC5261: the letter `LC_5_2_6_1` (= `LC126_26`, `LCRows F 5 2 6 1`) for the Res236W leaf

The letter is ALREADY in the tree (`Minimality.FootView126`: `lc126_or_fail_core`, `LC126Fail`, `LC126Tie`,
`lcTriAny_of_v126_cyc`, all 16 rims).  This file gives the leaf-facing forms:
* `G5261 x F` : the named residual guard (`¬ LC126Fail ∧ ¬ LC126Tie`),
* `lcTriAny_of_5261` : `OB1`, `s, t > 0`, `x3 = x0 + s (x4-x0) + t (x5-x0)`, `G5261` -> `LCTriAny F`,
* `lcTriAny_of_5261_main` : explicit inner products for the main rim 2-6-4-3-5 (facet signs
  `N2, N3, N4 < 0 < N6, N8` at the foot view `V126`, rim depths not alternating, no depth ties),
* `lcTriAny_of_5261_other` : the other sign masks seen on the stratum (`N2, N3, N4, N6 < 0`).
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.LC5261

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.T24.Kenobi Minimality.FootView126

variable {x : Fin 7 → ℝ³}

/-- The residual guard of `LC_5_2_6_1`: no failing rim (`#7`-`#16`) and no tie at the foot view. -/
def G5261 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := ¬ LC126Fail x F ∧ ¬ LC126Tie x F

theorem lcTriAny_of_5261 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hO : OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hG : G5261 x F) : LCTriAny F := by
  rcases lc126_or_fail_core (F := F) hO hs ht hx3 with h | h | h
  · exact h
  · exact absurd h hG.1
  · exact absurd h hG.2

/-- No height ties among `x0, x3, x4, x5, x6` at the foot view. -/
def NoHTie (x : Fin 7 → ℝ³) : Prop :=
  ∀ a ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)), ∀ b ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b →
    h126 x a ≠ h126 x b

theorem not_tie_of {F : S0xFac 9 s0x_S24 x} (h2 : ⟪F.N 2, V126 x⟫ ≠ 0) (h3 : ⟪F.N 3, V126 x⟫ ≠ 0)
    (h4 : ⟪F.N 4, V126 x⟫ ≠ 0) (h6 : ⟪F.N 6, V126 x⟫ ≠ 0) (h8 : ⟪F.N 8, V126 x⟫ ≠ 0)
    (hn : NoHTie x) : ¬ LC126Tie x F := by
  rintro (h | h | h | h | h | ⟨a, ha, b, hb, hab, he⟩)
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h6 h
  · exact h8 h
  · exact hn a ha b hb hab he

/-- **Main rim 2-6-4-3-5.**  Facet signs `N2, N3, N4 < 0 < N6, N8` at the foot view `V126` (= positive multiple
of `-footVec x2 x6 x1`), the rim depths `h6, h4, h3, h5` not alternating, no height ties. -/
theorem lcTriAny_of_5261_main {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hO : OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (n2 : ⟪F.N 2, V126 x⟫ < 0) (n3 : ⟪F.N 3, V126 x⟫ < 0) (n4 : ⟪F.N 4, V126 x⟫ < 0)
    (n6 : 0 < ⟪F.N 6, V126 x⟫) (n8 : 0 < ⟪F.N 8, V126 x⟫)
    (hAlt : ¬ AltQuad126 (h126 x 6) (h126 x 4) (h126 x 3) (h126 x 5)) (hn : NoHTie x) : LCTriAny F := by
  refine lcTriAny_of_5261 hO hs ht hx3 ⟨?_, not_tie_of n2.ne n3.ne n4.ne n6.ne' n8.ne' hn⟩
  intro hF
  dsimp only [LC126Fail] at hF
  rcases hF with h | h | h | h | h | h | h | h | h | h
  · exact hAlt h.2.2.2.2.2
  all_goals
    first
    | (obtain ⟨a1, a2, a3, a4, a5, -⟩ := h; linarith)

/-- **Other masks on the stratum** (`----+`, `-----`): `N2, N3, N4, N6 < 0` and no height ties; the
`N8` sign is free.  None of the failing rims `#7`-`#16` has this prefix. -/
theorem lcTriAny_of_5261_other {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hO : OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (n2 : ⟪F.N 2, V126 x⟫ < 0) (n3 : ⟪F.N 3, V126 x⟫ < 0) (n4 : ⟪F.N 4, V126 x⟫ < 0)
    (n6 : ⟪F.N 6, V126 x⟫ < 0) (n8 : ⟪F.N 8, V126 x⟫ ≠ 0) (hn : NoHTie x) : LCTriAny F := by
  refine lcTriAny_of_5261 hO hs ht hx3 ⟨?_, not_tie_of n2.ne n3.ne n4.ne n6.ne n8 hn⟩
  intro hF
  dsimp only [LC126Fail] at hF
  rcases hF with h | h | h | h | h | h | h | h | h | h
  all_goals
    first
    | (obtain ⟨a1, a2, a3, a4, a5, -⟩ := h; linarith)

end Minimality.LC5261
