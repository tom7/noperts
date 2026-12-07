module

public import Minimality.Type24TailF2
public import Minimality.Type24CoverK836Cell

/-!
# Type24TailCover (`OB1-TONGUE.md`, `OB1-TAIL-ASYM.md` sec. 5 & sec. 8, `FH.anal.txt`)

Tail cover skeleton in **first-failure form** (in `OB1-TONGUE.md` row order), plus:
- Discharge of `OB1-TONGUE.md` choice `22` (`tailCert_22`) from `choice22_pairG_id`.
- Discharge of the two single-triple families (`OB1-TONGUE.md` / `FH.anal.txt`):
  - **Support 240 (`T286 b1 hb0`):** `04625|46v3x62v3+|+n0x+n4`, covering note choices
    `01, 11, 21` (`tailCert_240`).
  - **Support 418 (`T287 a3 ha0`):** `04625|62v3x25v3+|+n3x-n4`, covering note choices
    `31, 32` (`tailCert_418`).
  Both close on the strict level-0 failure branch (`dd = 0`) via the exact rank-one alignment
  `pivC ρ σ + c * (failing_row - holding_row) = 0` (`ClosedOK 0`) and `pivLeaf_poly`,
  under `PivValid` + the alignment constant `c > 0` + the `dd ≥ 1` tie fallback (as `OB1-TONGUE.md`
  sec. 0 Failure 1 & `FD` showed that `T286 b1 hb0` and `T287 a3 ha0` do not close on the tie
  stratum `dd ≥ 1`).
- **Satisfiability at `tailWitX`:** `tailWitX` satisfies `PivValid` and the alignment `c > 0`
  (`c240 = 4042/625`, `c418 = 4334/625`) for both `T286` and `T287`.

Note on row ordering:
In `Type24TailLabels.lean`, `rowsL1_lex` orders `L1` as `[#0, #2, #1, #3]` and `rowsL2_lex` orders
`L2` as `[#0, #1, #3, #2]` relative to `OB1-TONGUE.md`. Here `rowL1_note` (`![0, 2, 1, 3]`) and
`rowL2_note` (`![0, 1, 3, 2]`) restore the note's order `#0, #1, #2, #3` so that the hold hypotheses
`∀ o < i, ...` and `∀ o < j, ...` match `FH.anal.txt` (`hb0` for `b1`, `ha0` for `a3`, etc.), and
note choice `22` is `(2, 2)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset Minimality Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2

namespace Minimality.T24.TailCover

/-! ### 1. Note-order rows and first-failure `TailCert` -/

/-- `L1` rows in `OB1-TONGUE.md` order (`#0: x0-x6`, `#1: x4-x6`, `#2: x6-x2`, `#3: x5-x6`). -/
noncomputable def rowL1_note (x : Fin 7 → ℝ³) (v p q r : Fin 7) (i : Fin 4) :
    Fin 2 → Fin 3 → Fin 3 → ℝ :=
  rowsL1_lex x v p q r (![0, 2, 1, 3] i)

/-- `L2` rows in `OB1-TONGUE.md` order (`#0: x2-x0`, `#1: x2-x4`, `#2: x6-x2`, `#3: x2-x5`). -/
noncomputable def rowL2_note (x : Fin 7 → ℝ³) (v p q r : Fin 7) (j : Fin 4) :
    Fin 2 → Fin 3 → Fin 3 → ℝ :=
  rowsL2_lex x v p q r (![0, 1, 3, 2] j)

/-- **Named hole certificate `TailCert x i j` (`i j : Fin 4`, first-failure form in note order):**
under frame nondegeneracy `(frameE x 1 0 2 6).det ≠ 0`, OB1 off-diagonals `≤ 0`, all earlier
note-order rows `o < i` of `L1` and `o < j` of `L2` holding (`LexPosL`), and row `i` of `L1`
and row `j` of `L2` both failing `LexPosL`, `IsRupert (univ.image x)` holds. -/
def TailCert (x : Fin 7 → ℝ³) (i j : Fin 4) : Prop :=
  (frameE x 1 0 2 6).det ≠ 0 →
  (∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0) →
  (∀ o : Fin 4, o < i →
    LexPosL (fun l : Fin 2 => pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 o l))) →
  (∀ o : Fin 4, o < j →
    LexPosL (fun l : Fin 2 => pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 o l))) →
  ¬ LexPosL (fun l : Fin 2 => pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 i l)) →
  ¬ LexPosL (fun l : Fin 2 => pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 j l)) →
  IsRupert (univ.image x)

private theorem level0_nonpos_of_not_lexPosL {r : Fin 2 → ℝ} (h : ¬ LexPosL r) : r 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  exact h ⟨0, fun l' hl' => absurd hl' (by simp), hlt⟩

private theorem level0_nonneg_of_lexPosL {r : Fin 2 → ℝ} (h : LexPosL r) : 0 ≤ r 0 := by
  obtain ⟨l, hl0, hlpos⟩ := h
  fin_cases l
  · exact hlpos.le
  · exact (hl0 0 (by decide)).ge

private theorem x6_ne_x2_of_frameE_det_ne {x : Fin 7 → ℝ³}
    (hE : (frameE x 1 0 2 6).det ≠ 0) : x 6 ≠ x 2 := by
  intro heq
  apply hE
  simp only [frameE, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, heq]
  ring

/-- **Discharge of `OB1-TONGUE.md` choice `22` (`i = 2, j = 2` in note order):**
`L1` `#2` and `L2` `#2` cannot both fail `LexPosL`, since their level-0 pairing sum is
`‖x 6 - x 2‖² > 0` (`choice22_pairG_id`). -/
theorem tailCert_22 (x : Fin 7 → ℝ³) : TailCert x 2 2 := by
  intro hE _ _ _ h1 h2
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

private theorem first_failure_fin4 {P : Fin 4 → Prop} (h : ∃ i : Fin 4, ¬ P i) :
    ∃ i : Fin 4, (∀ o : Fin 4, o < i → P o) ∧ ¬ P i := by
  by_cases h0 : P 0
  · by_cases h1 : P 1
    · by_cases h2 : P 2
      · by_cases h3 : P 3
        · obtain ⟨i, hi⟩ := h
          fin_cases i <;> contradiction
        · refine ⟨3, fun o ho => ?_, h3⟩
          fin_cases o <;> first | exact h0 | exact h1 | exact h2 | exact absurd ho (by decide)
      · refine ⟨2, fun o ho => ?_, h2⟩
        fin_cases o <;> first | exact h0 | exact h1 | exact absurd ho (by decide)
    · refine ⟨1, fun o ho => ?_, h1⟩
      fin_cases o <;> first | exact h0 | exact absurd ho (by decide)
  · exact ⟨0, fun o ho => absurd ho (by simp), h0⟩

/-- **Tail cover skeleton (`tail_cover`, first-failure form):**
on the tail region `T` (`edgeLeaf_L1_of_T` / `edgeLeaf_L2_of_T`), OB1 (`frameGram x 1 0 2 6 a b ≤ 0`
for `a ≠ b`), and the 16 named hole certificates `TailCert x i j`, `IsRupert (univ.image x)` holds. -/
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
    · have hex1 : ∃ i : Fin 4, ¬ LexPosL fun l : Fin 2 =>
          pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 i l) := by
        push Not at h1
        obtain ⟨o, ho⟩ := h1
        fin_cases o
        · exact ⟨0, ho⟩
        · exact ⟨2, ho⟩
        · exact ⟨1, ho⟩
        · exact ⟨3, ho⟩
      have hex2 : ∃ j : Fin 4, ¬ LexPosL fun l : Fin 2 =>
          pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 j l) := by
        push Not at h2
        obtain ⟨o, ho⟩ := h2
        fin_cases o
        · exact ⟨0, ho⟩
        · exact ⟨1, ho⟩
        · exact ⟨3, ho⟩
        · exact ⟨2, ho⟩
      obtain ⟨i, hhold1, hfail1⟩ := first_failure_fin4 hex1
      obtain ⟨j, hhold2, hfail2⟩ := first_failure_fin4 hex2
      exact hcert i j (frameE_det_ne_of_fac F) hGo hhold1 hhold2 hfail1 hfail2

/-- **Tail cover with choice `22` (`(2, 2)`) discharged:**
requires `TailCert x i j` only for the remaining 15 choices `(i, j) ≠ (2, 2)`. -/
theorem tail_cover' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hg36 : F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hcert : ∀ i j : Fin 4, (i, j) ≠ (2, 2) → TailCert x i j) :
    IsRupert (univ.image x) := by
  refine tail_cover F hC hs ht hx3 hg1 hg3 hg5 hg6 hg13 hg56 hg36 hGo fun i j => ?_
  by_cases hij : (i, j) = (2, 2)
  · rcases Prod.ext_iff.mp hij with ⟨rfl, rfl⟩
    exact tailCert_22 x
  · exact hcert i j hij

/-! ### 2. Single-triple certificates: `T286` (support 240, choices `01, 11, 21`) and `T287` (support 418, choices `31, 32`) -/

/-- The 5-cycle `04625` used by both `T286` (`S240`) and `T287` (`S418`). -/
def c04625 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]

theorem c04625_inj : Function.Injective c04625 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

def nu04625 (Y : Fin 7 → Fin 3 → ℝ) (j : ZMod 5) : Fin 3 → ℝ :=
  cross3 (Y (c04625 (j + 1)) - Y (c04625 j)) (Y (c04625 (j + 2)) - Y (c04625 j))

/-- Symbolic `ρ` for `T286` (`04625|46v3x62v3+|+n0x+n4`, support 240). -/
def rho240 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (cross3 (Y 6 - Y 4) (Y 3 - Y 4)) (cross3 (Y 2 - Y 6) (Y 3 - Y 6))

/-- Symbolic `σ` for `T286` (`04625|46v3x62v3+|+n0x+n4`, support 240). -/
def sig240 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (nu04625 Y 0) (nu04625 Y 4)

/-- Symbolic `ρ` for `T287` (`04625|62v3x25v3+|+n3x-n4`, support 418). -/
def rho418 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (cross3 (Y 2 - Y 6) (Y 3 - Y 6)) (cross3 (Y 5 - Y 2) (Y 3 - Y 2))

/-- Symbolic `σ` for `T287` (`04625|62v3x25v3+|+n3x-n4`, support 418). -/
def sig418 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (nu04625 Y 3) (-(nu04625 Y 4))

private theorem pairG_pivC_pos_of_align {x : Fin 7 → ℝ³} (ρ σ : Fin 3 → ℝ)
    (R1 R0 : Fin 3 → Fin 3 → ℝ) (c : ℝ) (hc : 0 < c)
    (hid : ∀ a b : Fin 3, pivC ρ σ a b + c * (R1 a b - R0 a b) = 0)
    (h1 : pairG (frameGram x 1 0 2 6) R1 < 0)
    (h0 : 0 ≤ pairG (frameGram x 1 0 2 6) R0) :
    0 < pairG (frameGram x 1 0 2 6) (pivC ρ σ) := by
  have hsum : pairG (frameGram x 1 0 2 6) (pivC ρ σ) +
      c * (pairG (frameGram x 1 0 2 6) R1 - pairG (frameGram x 1 0 2 6) R0) = 0 := by
    simp only [pairG, Fin.sum_univ_three]
    have e00 := hid 0 0; have e01 := hid 0 1; have e02 := hid 0 2
    have e10 := hid 1 0; have e11 := hid 1 1; have e12 := hid 1 2
    have e20 := hid 2 0; have e21 := hid 2 1; have e22 := hid 2 2
    linear_combination frameGram x 1 0 2 6 0 0 * e00 + frameGram x 1 0 2 6 0 1 * e01 +
      frameGram x 1 0 2 6 0 2 * e02 + frameGram x 1 0 2 6 1 0 * e10 +
      frameGram x 1 0 2 6 1 1 * e11 + frameGram x 1 0 2 6 1 2 * e12 +
      frameGram x 1 0 2 6 2 0 * e20 + frameGram x 1 0 2 6 2 1 * e21 +
      frameGram x 1 0 2 6 2 2 * e22
  nlinarith

/-- **Support 240 (`T286 b1 hb0`):** proves `TailCert x i 1` (covering note choices `01, 11, 21`)
from `PivValid` for `T286`, the rank-one alignment `pivC (rho240 Y) (sig240 Y) + c (b1 - hb0) = 0`
(`c > 0`), and the `dd ≥ 1` tie fallback `pairG G (b1, 0) = 0 → IsRupert (univ.image x)`. -/
theorem tailCert_240 {x : Fin 7 → ℝ³} (hinj : Function.Injective x) (i : Fin 4)
    (q0 s0 : Fin 3 → ℝ)
    (hpiv : PivValid (frameY x 1 0 2 6) c04625 (rho240 (frameY x 1 0 2 6))
      (sig240 (frameY x 1 0 2 6)) q0 s0)
    (halign : ∃ c : ℝ, 0 < c ∧ ∀ a b : Fin 3,
      pivC (rho240 (frameY x 1 0 2 6)) (sig240 (frameY x 1 0 2 6)) a b +
        c * (rowL2_note x 1 0 2 6 1 0 a b - rowL2_note x 1 0 2 6 0 0 a b) = 0)
    (htie : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 1 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x i 1 := by
  intro hE _ _ hhold2 _ hfail2
  have hle : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 1 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL hfail2
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hb0 : 0 ≤ pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0) :=
      level0_nonneg_of_lexPosL (hhold2 0 (by decide))
    obtain ⟨c, hc, hid⟩ := halign
    have hpivG := pairG_pivC_pos_of_align (rho240 (frameY x 1 0 2 6)) (sig240 (frameY x 1 0 2 6))
      (rowL2_note x 1 0 2 6 1 0) (rowL2_note x 1 0 2 6 0 0) c hc hid hlt hb0
    exact pivLeaf_poly x 1 0 2 6 hE hinj (k := 5) (by norm_num) c04625 c04625_inj
      (rho240 (frameY x 1 0 2 6)) (sig240 (frameY x 1 0 2 6)) q0 s0
      hpiv.1 hpiv.2.1 hpiv.2.2.1 hpiv.2.2.2 hpivG
  · exact htie heq

/-- **Support 418 (`T287 a3 ha0`):** proves `TailCert x 3 j` (covering note choices `31, 32`)
from `PivValid` for `T287`, the rank-one alignment `pivC (rho418 Y) (sig418 Y) + c (a3 - ha0) = 0`
(`c > 0`), and the `dd ≥ 1` tie fallback `pairG G (a3, 0) = 0 → IsRupert (univ.image x)`. -/
theorem tailCert_418 {x : Fin 7 → ℝ³} (hinj : Function.Injective x) (j : Fin 4)
    (q0 s0 : Fin 3 → ℝ)
    (hpiv : PivValid (frameY x 1 0 2 6) c04625 (rho418 (frameY x 1 0 2 6))
      (sig418 (frameY x 1 0 2 6)) q0 s0)
    (halign : ∃ c : ℝ, 0 < c ∧ ∀ a b : Fin 3,
      pivC (rho418 (frameY x 1 0 2 6)) (sig418 (frameY x 1 0 2 6)) a b +
        c * (rowL1_note x 1 0 2 6 3 0 a b - rowL1_note x 1 0 2 6 0 0 a b) = 0)
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 3 0) = 0 →
      IsRupert (univ.image x)) :
    TailCert x 3 j := by
  intro hE _ hhold1 _ hfail1 _
  have hle : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 3 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL hfail1
  rcases lt_or_eq_of_le hle with hlt | heq
  · have ha0 : 0 ≤ pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) :=
      level0_nonneg_of_lexPosL (hhold1 0 (by decide))
    obtain ⟨c, hc, hid⟩ := halign
    have hpivG := pairG_pivC_pos_of_align (rho418 (frameY x 1 0 2 6)) (sig418 (frameY x 1 0 2 6))
      (rowL1_note x 1 0 2 6 3 0) (rowL1_note x 1 0 2 6 0 0) c hc hid hlt ha0
    exact pivLeaf_poly x 1 0 2 6 hE hinj (k := 5) (by norm_num) c04625 c04625_inj
      (rho418 (frameY x 1 0 2 6)) (sig418 (frameY x 1 0 2 6)) q0 s0
      hpiv.1 hpiv.2.1 hpiv.2.2.1 hpiv.2.2.2 hpivG
  · exact htie heq

/-! ### 3. Satisfiability at `tailWitX` (`M = 22/5`, `s = t = 4`) -/

private noncomputable def tailWitY : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![9/5, 18/5, 22/5],
    ![11/10, 1/10, 1], ![11/10, 4/5, 1/10], ![0, 0, 1]]

private theorem tailWit_frameE_det : (frameE tailWitX 1 0 2 6).det = 1 := by
  simp only [frameE, tailWitX, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
  norm_num

private theorem tailWit_frameY (i : Fin 7) : frameY tailWitX 1 0 2 6 i = tailWitY i := by
  have hE1 : frameE tailWitX 1 0 2 6 = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [frameE, tailWitX]
  ext c
  simp only [frameY, hE1, inv_one, Matrix.one_mulVec]
  fin_cases i <;> fin_cases c <;> simp [tailWitX, tailWitY]

private theorem tailWit_frameY_fun : frameY tailWitX 1 0 2 6 = tailWitY :=
  funext tailWit_frameY

private theorem zmod5_add1 :
    ((0 : ZMod 5) + 1 = 1) ∧ ((1 : ZMod 5) + 1 = 2) ∧ ((2 : ZMod 5) + 1 = 3) ∧
      ((3 : ZMod 5) + 1 = 4) ∧ ((4 : ZMod 5) + 1 = 0) := by decide

private theorem zmod5_add2 :
    ((0 : ZMod 5) + 2 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧ ((2 : ZMod 5) + 2 = 4) ∧
      ((3 : ZMod 5) + 2 = 0) ∧ ((4 : ZMod 5) + 2 = 1) := by decide

private theorem tailWit_rho240_val :
    rho240 tailWitY = ![-135360/10000, -270720/10000, -255680/10000] := by
  ext c; fin_cases c <;> (simp [rho240, cross3, tailWitY]; norm_num)

private theorem tailWit_sig240_val :
    sig240 tailWitY = ![-860/10000, -860/10000, -8600/10000] := by
  ext c; fin_cases c <;>
    (simp [sig240, nu04625, c04625, zmod5_add1, zmod5_add2, cross3, tailWitY]; norm_num)

private theorem tailWit_rho418_val :
    rho418 tailWitY = ![-141840/10000, -204880/10000, -346720/10000] := by
  ext c; fin_cases c <;> (simp [rho418, cross3, tailWitY]; norm_num)

private theorem tailWit_sig418_val :
    sig418 tailWitY = ![-880/10000, -7040/10000, -880/10000] := by
  ext c; fin_cases c <;>
    (simp [sig418, nu04625, c04625, zmod5_add1, zmod5_add2, cross3, tailWitY]; norm_num)

private theorem zc5 (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem tailWit_pivValid_240 :
    PivValid (frameY tailWitX 1 0 2 6) c04625
      (rho240 (frameY tailWitX 1 0 2 6)) (sig240 (frameY tailWitX 1 0 2 6))
      ![-185360, -370720, -355680] ![-1860, -1860, -9600] := by
  rw [tailWit_frameY_fun, tailWit_rho240_val, tailWit_sig240_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w hwi hwi1
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl hwi | exact absurd rfl hwi1 |
        norm_num [Matrix.det_fin_three, tailWitY, c04625]
  · intro i w hwi hwi1
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl hwi | exact absurd rfl hwi1 |
        norm_num [Matrix.det_fin_three, tailWitY, c04625]
  · intro i
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [RimCell.omega, Matrix.det_fin_three, tailWitY, c04625]
  · intro i
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [RimCell.omega, Matrix.det_fin_three, tailWitY, c04625]

theorem tailWit_align_240 :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : Fin 3,
      pivC (rho240 (frameY tailWitX 1 0 2 6)) (sig240 (frameY tailWitX 1 0 2 6)) a b +
        c * (rowL2_note tailWitX 1 0 2 6 1 0 a b - rowL2_note tailWitX 1 0 2 6 0 0 a b) = 0 := by
  refine ⟨4042 / 625, by norm_num, fun a b => ?_⟩
  simp only [rowL2_note, rowsL2_lex, tailWit_frameY_fun, tailWit_rho240_val, tailWit_sig240_val]
  fin_cases a <;> fin_cases b <;>
    (simp only [pivC, symOuter, tailWitY, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; norm_num)

theorem tailWit_pivValid_418 :
    PivValid (frameY tailWitX 1 0 2 6) c04625
      (rho418 (frameY tailWitX 1 0 2 6)) (sig418 (frameY tailWitX 1 0 2 6))
      ![-191840, -304880, -446720] ![-1880, -8040, -1880] := by
  rw [tailWit_frameY_fun, tailWit_rho418_val, tailWit_sig418_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w hwi hwi1
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl hwi | exact absurd rfl hwi1 |
        norm_num [Matrix.det_fin_three, tailWitY, c04625]
  · intro i w hwi hwi1
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl hwi | exact absurd rfl hwi1 |
        norm_num [Matrix.det_fin_three, tailWitY, c04625]
  · intro i
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [RimCell.omega, Matrix.det_fin_three, tailWitY, c04625]
  · intro i
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [RimCell.omega, Matrix.det_fin_three, tailWitY, c04625]

theorem tailWit_align_418 :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : Fin 3,
      pivC (rho418 (frameY tailWitX 1 0 2 6)) (sig418 (frameY tailWitX 1 0 2 6)) a b +
        c * (rowL1_note tailWitX 1 0 2 6 3 0 a b - rowL1_note tailWitX 1 0 2 6 0 0 a b) = 0 := by
  refine ⟨4334 / 625, by norm_num, fun a b => ?_⟩
  simp only [rowL1_note, rowsL1_lex, tailWit_frameY_fun, tailWit_rho418_val, tailWit_sig418_val]
  fin_cases a <;> fin_cases b <;>
    (simp only [pivC, symOuter, tailWitY, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val]; norm_num)

end Minimality.T24.TailCover
