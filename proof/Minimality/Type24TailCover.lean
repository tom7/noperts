module

public import Minimality.Type24TailF2

/-!
# Type24TailCover (`OB1-TONGUE.md`, `OB1-TAIL-ASYM.md` sec. 5)

Tail cover skeleton with the 16 hole certificates `TailCert x i j` (`i j : Fin 4`) as named
`Prop`s, plus the discharge of `OB1-TONGUE.md` choice `22` — which in Lean's `rowsL1_lex` /
`rowsL2_lex` indexing is `(i, j) = (1, 3)` (`rowsL1_lex ... 1` = `x 6 - x 2` paired with
`x 3 - x 2` / `x 2 - x 0`; `rowsL2_lex ... 3` = `x 6 - x 2` paired with `x 6 - x 3` /
`x 0 - x 3`) — via `choice22_pairG_id`.

Main results:
- `TailCert x i j`: the exact per-choice `(i, j)` hole-closing condition consumed by `tail_cover`
  when both `L1` row `i` and `L2` row `j` fail `LexPosL` under the OB1 frame Gram `frameGram x 1 0 2 6`.
- `tailCert_13`: unconditional proof of `TailCert x 1 3` (`OB1-TONGUE.md` choice `22`) from
  `choice22_pairG_id` (`pairG G (L1 row 1, 0) + pairG G (L2 row 3, 0) = ‖x 6 - x 2‖² > 0`).
- `tail_cover` / `tail_cover'`: on the tail region `T` (hypotheses of `edgeLeaf_L1_of_T` and
  `edgeLeaf_L2_of_T`), OB1 (`frameGram x 1 0 2 6 a b ≤ 0` for `a ≠ b`), and `TailCert x i j`
  (with `(1, 3)` already discharged in `tail_cover'`), `IsRupert (univ.image x)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset Minimality Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2

namespace Minimality.T24.TailCover

/-- **Named hole certificate `TailCert x i j` (`i j : Fin 4`):**
under frame nondegeneracy `(frameE x 1 0 2 6).det ≠ 0` and the OB1 off-diagonal condition
`frameGram x 1 0 2 6 a b ≤ 0` (`a ≠ b`), if `L1` row `i` and `L2` row `j` both fail
`LexPosL`, then `IsRupert (univ.image x)`. -/
def TailCert (x : Fin 7 → ℝ³) (i j : Fin 4) : Prop :=
  (frameE x 1 0 2 6).det ≠ 0 →
  (∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0) →
  ¬ LexPosL (fun l : Fin 2 => pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 i l)) →
  ¬ LexPosL (fun l : Fin 2 => pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 j l)) →
  IsRupert (univ.image x)

private theorem level0_nonpos_of_not_lexPosL {r : Fin 2 → ℝ} (h : ¬ LexPosL r) : r 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  exact h ⟨0, fun l' hl' => absurd hl' (by simp), hlt⟩

private theorem x6_ne_x2_of_frameE_det_ne {x : Fin 7 → ℝ³}
    (hE : (frameE x 1 0 2 6).det ≠ 0) : x 6 ≠ x 2 := by
  intro heq
  apply hE
  simp only [frameE, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, heq]
  ring

/-- **Discharge of `OB1-TONGUE.md` choice `22` (Lean indices `i = 1, j = 3`):**
`L1` row 1 (`<x 6 - x 2, x 3 - x 2>`) and `L2` row 3 (`<x 6 - x 2, x 6 - x 3>`) cannot both
fail `LexPosL`, because their level-0 pairing sum is `‖x 6 - x 2‖² > 0` (`choice22_pairG_id`). -/
theorem tailCert_13 (x : Fin 7 → ℝ³) : TailCert x 1 3 := by
  intro hE _ h1 h2
  have hle1 : pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 1 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL h1
  have hle2 : pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 3 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL h2
  have hid := choice22_pairG_id x 1 0 2 6 hE
  have hne : x 6 - x 2 ≠ 0 := sub_ne_zero.mpr (x6_ne_x2_of_frameE_det_ne hE)
  have hpos : 0 < ‖x 6 - x 2‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  linarith

private theorem frameE_det_ne_of_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (frameE x 1 0 2 6).det ≠ 0 := by
  have T := type24OfFac F
  have hdet : (frameE x 1 0 2 6).det = det24 x := by
    rw [det24, vol3]
    simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
    ring
  rw [hdet]
  exact T.det_ne

/-- **Tail cover skeleton (`tail_cover`):**
on the tail region `T` (the hypotheses of `edgeLeaf_L1_of_T` and `edgeLeaf_L2_of_T`),
the OB1 off-diagonal condition `frameGram x 1 0 2 6 a b ≤ 0` (`a ≠ b`), and the 16 named
hole certificates `TailCert x i j`, `IsRupert (univ.image x)` holds. -/
theorem tail_cover {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hg36 : F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hcert : ∀ i j : Fin 4, TailCert x i j) :
    IsRupert (univ.image x) := by
  by_cases h1 : ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 o l)
  · exact edgeLeaf_L1_of_T F hC hs ht hx3 hg1 hg3 hg13 hg36 h1
  · by_cases h2 : ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
        pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 o l)
    · exact edgeLeaf_L2_of_T F hC hs ht hx3 hg5 hg6 hg56 hg36 h2
    · push Not at h1 h2
      obtain ⟨i, hi⟩ := h1
      obtain ⟨j, hj⟩ := h2
      exact hcert i j (frameE_det_ne_of_fac F) hGo hi hj

/-- **Tail cover with choice `22` (`(1, 3)`) discharged:**
requires `TailCert x i j` only for the remaining 15 choices `(i, j) ≠ (1, 3)`. -/
theorem tail_cover' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hg36 : F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hcert : ∀ i j : Fin 4, (i, j) ≠ (1, 3) → TailCert x i j) :
    IsRupert (univ.image x) := by
  refine tail_cover F hC hs ht hx3 hg1 hg3 hg5 hg6 hg13 hg56 hg36 hGo fun i j => ?_
  by_cases hij : (i, j) = (1, 3)
  · rcases Prod.ext_iff.mp hij with ⟨rfl, rfl⟩
    exact tailCert_13 x
  · exact hcert i j hij

end Minimality.T24.TailCover
