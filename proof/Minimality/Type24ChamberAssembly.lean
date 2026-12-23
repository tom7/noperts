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

@[expose] public section

/-!
# Type 24 Chamber Assembly (`Type24ChamberAssembly`)

Reduces `Open24Rupert` to the core predicate `CoreRest`: off `OB1` by `OSpec.resW_dispatch_final`, and on `OB1`
after removing `LCTriAny F` and `Gen.FreeAny x`.  (The former tail / collar / moat region theorems were not used by
the proof of `CoreRest` and are gone, 2026-12-23.)

`s, t > 0` with `x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)` come from the Lemma-M decomposition
(`RimFromSigns.lemmaM_quad_decomp`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.ChamberAssembly

open scoped RealInnerProductSpace
open Finset Minimality Minimality.Frame Minimality.CoverOB1 Minimality.H21 Minimality.H24K.SAT
  Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Kenobi Minimality.T24.TailHinge

/-- Every `OB1` hole point outside `LCTriAny` and `Gen.FreeAny` is Rupert (stated with `¬ IsRupert` among the
hypotheses, so that the pieces, which conclude `False`, may use it). -/
def CoreRest : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
    OB1 x → Hole24 x F → ¬ LCTriAny F → ¬ Gen.FreeAny x →
    ∀ s t : ℝ, 0 < s → 0 < t → x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) →
    ¬ IsRupert (univ.image x) → IsRupert (univ.image x)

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
    obtain ⟨s, t, hs, ht, _, hx3⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
    by_cases hRup : IsRupert (univ.image x)
    · exact hRup
    · exact h x F hO hH hL hF s t hs ht hx3 hRup
  rcases Minimality.T24.OSpec.all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  exact Minimality.T24.OSpec.resW_dispatch_final hH hO hr

end Minimality.T24.ChamberAssembly
