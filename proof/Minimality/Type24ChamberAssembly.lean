/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailRegion
public import Minimality.Type24CollarFinal
public import Minimality.Type24Moat
public import Minimality.Type24Kenobi
public import Minimality.GenericFree
public import Minimality.Type24KenobiFree

@[expose] public section

/-!
# Type 24 Chamber Assembly (`Type24ChamberAssembly`)

*(Note: `proof/Minimality/Type24Chamber.lean` already exists on `fewer-faces` for `ChamR`/shape
facts, so this new assembly file is named `Type24ChamberAssembly.lean`.)*

Reduces `Open24Rupert` to a single named core predicate `CoreRest`, by splitting the
`OB1 x ∧ Hole24 x F` case of `Kenobi.open24Rupert_of_kenobiF` into:
- `T`: `TailRegion.tail_region_rupert` (`Type24TailRegion.lean:21`)
- `collar`: `CollarFinal.collar_cover_final_v` (`Type24CollarFinal.lean:245`, with
  `CollarOpenI2Low' x` included in `CarvedOutCollar` so it moves into `CoreRest`'s domain)
- `moat`: `Moat.moat_rupert` (`Type24Moat.lean:1748`)
- `LCTriAny F` and `Gen.FreeAny x` (as in `KenobiOpenF`).

## Step 1: Extracting chamber data from `OB1 x` and `Hole24 x F`
- `CbarIn x`: `hH.1.1` (`HoleLeaf.1`, `Type24HoleReduce.lean:411,509`).
- `0 < Delta24 x`: `hC.2.2.2` (fourth conjunct of `CbarIn x`).
- Lemma-M decomposition: `Minimality.T24.RimFromSigns.lemmaM_quad_decomp F`
  (`RimFromSigns.lean:386`) yields `s, t > 0` with `x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)`.
- `hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0`: directly from
  `hO : H24K.SAT.OB1 x` (`CornerOB1.lean:29`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.ChamberAssembly

open scoped RealInnerProductSpace
open Finset Minimality Minimality.Frame Minimality.CoverOB1 Minimality.H21 Minimality.H24K.SAT
  Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Kenobi Minimality.T24.TailHinge
  Minimality.T24.TailRegion Minimality.T24.CollarFinal Minimality.T24.CollarWireG1
  Minimality.T24.Moat

/-- The `T`-region carved-out hypotheses (`TailRegion.tail_region_rupert`). -/
def CarvedOutT (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  F.f 4 (x 3) ≤ F.f 4 (x 2) ∧ F.f 6 (x 6) ≤ F.f 6 (x 4) ∧
  F.f 2 (x 3) ≤ F.f 2 (x 6) ∧ F.f 8 (x 2) ≤ F.f 8 (x 5) ∧
  (F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4)) ∧
  (F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5)) ∧
  (F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))

/-- The collar carved-out hypotheses (`CollarFinal.collar_cover_final_v`), including
`CollarOpenI2Low' x` so that `¬ CollarOpenI2Low' x` on the collar stays in `CoreRest`. -/
def CarvedOutCollar (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  F.f 4 (x 3) < F.f 4 (x 2) ∧ F.f 6 (x 6) < F.f 6 (x 4) ∧
  F.f 2 (x 3) < F.f 2 (x 6) ∧ F.f 8 (x 5) < F.f 8 (x 2) ∧
  0 < PhiA (frameY x 1 0 2 6) ∧ 0 < PhiB (frameY x 1 0 2 6) ∧
  CollarOpenI2Low' x

/-- The moat carved-out hypotheses (`Moat.moat_rupert`). -/
def CarvedOutMoat (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < Minimality.Delta24 x ∧
  1 < frameY x 1 0 2 6 3 1 ∧ 1 < frameY x 1 0 2 6 3 2 ∧
  F.f 4 (x 2) < F.f 4 (x 3) ∧ F.f 2 (x 6) < F.f 2 (x 3) ∧
  0 ≤ PhiA (frameY x 1 0 2 6) ∧ 0 ≤ PhiB (frameY x 1 0 2 6)

/-- Union of the three proved carve-outs (`T`, `collar`, `moat`), plus the trivially closed case `IsRupert` itself
(added 2026-12-13 so that the open pieces downstream of `CoreRestDomain` may assume `¬ IsRupert`: their view
lemmas conclude `IsRupert`, while the pieces are stated as `→ False`). -/
def CarvedOut (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (_s _t : ℝ) : Prop :=
  IsRupert (univ.image x) ∨ CarvedOutT x F ∨ CarvedOutCollar x F ∨ CarvedOutMoat x F

/-- [OPEN] The remaining core predicate: every `OB1` hole point outside `LCTriAny`,
`Gen.FreeAny`, and `CarvedOut` is Rupert. -/
def CoreRest : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
    OB1 x → Hole24 x F → ¬ LCTriAny F → ¬ Gen.FreeAny x →
    ∀ s t : ℝ, 0 < s → 0 < t → x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) →
    ¬ CarvedOut x F s t → IsRupert (univ.image x)

/-- Extract `frameGram x 1 0 2 6 a b ≤ 0` for `a ≠ b` from `H24K.SAT.OB1 x`. -/
theorem frameGram_offdiag_nonpos_of_OB1 {x : Fin 7 → ℝ³} (hO : OB1 x) :
    ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0 := by
  obtain ⟨h02, h06, h26⟩ := hO
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · simpa [frameGram] using h02
  · simpa [frameGram] using h06
  · simpa [frameGram, real_inner_comm] using h02
  · exact absurd rfl hab
  · simpa [frameGram] using h26
  · simpa [frameGram, real_inner_comm] using h06
  · simpa [frameGram, real_inner_comm] using h26
  · exact absurd rfl hab

/-- **Chamber assembly:** `Open24Rupert` follows from the single open core predicate `CoreRest`. -/
theorem open24Rupert_of_coreRest (h : CoreRest) : Open24Rupert := by
  intro x fs hh hH
  let F := mkFac24 fs hh
  by_cases hO : H24K.SAT.OB1 x
  · by_cases hL : LCTriAny F
    · exact isRupert_of_LCTriAny F hL
    by_cases hF : Gen.FreeAny x
    · exact Gen.freeAny_isRupert hF
    have hC : CbarIn x := hH.1.1
    have hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0 :=
      frameGram_offdiag_nonpos_of_OB1 hO
    obtain ⟨s, t, hs, ht, _, hx3⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
    by_cases hCarved : CarvedOut x F s t
    · rcases hCarved with hRup | hT | hCollar | hMoat
      · exact hRup
      · exact tail_region_rupert F hC hs ht hx3
          hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2.1 hT.2.2.2.2.2.2 hGo
      · exact collar_cover_final_v F hC hs ht hx3
          hCollar.1 hCollar.2.1 hCollar.2.2.1 hCollar.2.2.2.1 hGo
          hCollar.2.2.2.2.1 hCollar.2.2.2.2.2.1 hCollar.2.2.2.2.2.2
      · exact moat_rupert F hC hs ht hx3 hMoat.1
          hMoat.2.1 hMoat.2.2.1 hMoat.2.2.2.1 hMoat.2.2.2.2.1 hMoat.2.2.2.2.2.1
          hMoat.2.2.2.2.2.2 hGo
    · exact h x F hO hH hL hF s t hs ht hx3 hCarved
  rcases Minimality.T24.OSpec.all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  exact Minimality.T24.OSpec.resW_dispatch_final hH hO hr

/-- Satisfiability of `CoreRest`'s geometric/chamber hypotheses (`OB1`, `CbarIn`, Lemma-M
`s, t > 0`, and `¬ CarvedOut` via `¬ (1 < b3)` and `g1 < 0`) at an explicit rational frame. -/
example : let Y : Fin 7 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![1, 1/2, 3/2], ![1, 1/4, 5/4], ![1, 3/4, 1/4], ![0, 0, 1]]
    let s : ℝ := 8 / 7
    let t : ℝ := 2 / 7
    let ω3 : ℝ := 1
    let ω4 : ℝ := 5
    let ω5 : ℝ := 3
    (0 < s ∧ 0 < t ∧ Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)) ∧
    (0 < ω3 ∧ 0 < ω4 ∧ 0 < ω5 ∧ 0 < ω3 * ω4 * ω5 - ω3 - ω4 - ω5 - 2) ∧
    (Y 3 1 + Y 3 2 - ω3 * Y 3 0 = 1 ∧
     Y 4 0 + Y 4 2 - ω4 * Y 4 1 = 1 ∧
     Y 5 0 + Y 5 1 - ω5 * Y 5 2 = 1) ∧
    (¬ 1 < Y 3 1) ∧
    ((Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det > 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Matrix.det_fin_three]

end Minimality.T24.ChamberAssembly
