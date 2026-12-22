module

public import Minimality.Type24WCOrder
public import Minimality.FrontDiag
public import Minimality.EdgeViewLink
public import Minimality.Type24SAT.K24.CornerOB1

/-!
# Type 24: Lex leaves on the wall line of facet `016` (Lemma F4 and the Seesaw corollary)

Formalizes (and referees) Lemma F4 and Corollary (S1)-(S3) of nopert229 notes/FABLE-TRI-REPLY.md section 1.
Wall line of facet `016`: `capView x 1 η cc = e_a + η e_b + cc e_c` (`e_a = x 0 - x 1`, `e_b = x 2 - x 1`,
`e_c = x 6 - x 1`), `η → 0+`.  Facet `016` vanishes at `η = 0` and is back for `η > 0`; every other facet sign
and every depth comparison that is strict at `η = 0` persists for small `η > 0`.  Depths `z_v = ⟪x v - x 1, w⟫`.

* `wall_cellAt_eventually`: strict facet signs at `w0 = capView x 1 0 cc` (all facets of the cell except `016`)
  give the open cell at `capView x 1 η cc` for all small `η > 0`.
* `wall_q4_lexAny` (generic): any 4-rim cell on the wall line with one strictly negative and one strictly positive
  diagonal form at `w0` ("not a crown") gives `Gen.LexAny`.
* Open-cell certificate `cellAt0526_lexAny` (any view `w` with `CellAt`, depths `⟪x v, w⟫` not a crown).
* The foot `r60 = (g_a - G_ac) / (g_c - G_ac)` of the tie `z0 = z6` on the wall line (`wall_z0_sub_z6`).
* Pruned 11-27 pass 3 (see TOOLBOX-LEAN; the cell framework `Type24Cell.lean` / the wall covers keep the statements):
  `cellAt0236_lexAny`, `cellAt0536_lexAny`, `cell0526_lexAny`, `cell0236_lexAny`, `cell0536_lexAny`,
  Lemma F4 `wallFoot_a` / `_b` / `_c`, the Seesaw `seesaw_S1` / `S2` / `S3` and their `HoleLeaf` forms.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC

namespace Minimality.T24.WallFoot

variable {x : Fin 7 → ℝ³}

/-! ## The wall line -/

private theorem ev_wall {A B : ℝ} (h : 0 < A) : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < A + η * B := by
  have hc : Continuous (fun η : ℝ => A + η * B) := by fun_prop
  have ht : Tendsto (fun η : ℝ => A + η * B) (𝓝 0) (𝓝 A) := by
    simpa using hc.tendsto 0
  exact nhdsWithin_le_nhds (ht.eventually (lt_mem_nhds h))

/-! ## Facet values at `w0` -/

theorem omega35_gt_one (hC : CbarIn x) : 1 < omega3 x * omega5 x := by
  refine omega_prod_gt_one hC.1 hC.2.2.1 hC.2.1 ?_
  have h := hC.2.2.2
  unfold Delta24 at h
  linarith [show omega3 x * omega5 x * omega4 x = omega3 x * omega4 x * omega5 x by ring]

/-! ## The three 4-rim cells on the wall line -/

/-- Rim `0.5.2.6` (vertices `1, 3, 4` hidden). -/
def c0526 : ZMod 4 → Fin 7 := ![0, 5, 2, 6]
def U0526 : Finset (Fin 9) := {3, 4, 6, 7, 8}

theorem c0526_inj : Function.Injective c0526 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Rim `0.2.3.6` (vertices `1, 4, 5` hidden). -/
def c0236 : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
def U0236 : Finset (Fin 9) := {2, 3, 4, 6, 8}

theorem c0236_inj : Function.Injective c0236 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private theorem c0536_inj' : Function.Injective Cell0234.c0536 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-! ## Open-cell certificates (any view of the open cell, not only the wall line)

For use as cell certificates: a view `w` in the open cell (`CellAt`) whose rim depths are not a crown gives
`Gen.LexAny`.  No hidden-vertex condition is needed (the Lex leaf only uses the rim cycle `S0xCycUD`). -/

/-! ## Lemma F4 in Fable's form: the foot `r60` -/

/-- The foot of the tie `z0 = z6` on the wall line: `r60 = (g_a - G_ac) / (g_c - G_ac)`. -/
noncomputable def r60 (x : Fin 7 → ℝ³) : ℝ :=
  (⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) /
    (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫)

end Minimality.T24.WallFoot
