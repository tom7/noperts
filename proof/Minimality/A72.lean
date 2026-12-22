module
public import Minimality.A70
public import Minimality.R16Lex
public import Minimality.ChainTails3

@[expose] public section

set_option autoImplicit false

/-!
# A72: the wall split keys K6 and K5 in general row form (Astra A72 sec. 2b-2e)

Frame `x1 = 0`, `A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1`, `dd = det3 A B C`.
View: `R = -xs A + y B + f C` (`xs, y, f > 0`) on facet 046 (`n4(R) = 0`), then the tilt `-A`
(lex `(R, -A, 0)`), so facet 4 is strictly down.  Base edge `6-1`, determinant rows
`dd * det3 e (x1 - x6) R`.
* K6: rim `1-2-3-4-6`, corner `2`, up facets `5, 7, 8`, down `0,1,2,3,4,6`.
* K5: rim `1-2-5-3-4-6`, corner `5`, up facets `5, 6, 7, 8`, down `0,1,2,3,4`.
-/

namespace Minimality.A72

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70

variable {x : Fin 7 → ℝ³}

theorem rowsK5 : ∀ i j : ZMod 6, i ≠ 5 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 5) := by decide

/-- Automatic determinant rise of the edge `12` against the base `61` (times `dd`). -/
theorem auto_det12 (F : S0xFac 9 s0x_S24 x) {xs y f : ℝ} (hx : 0 < xs) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1)) :
    0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 1 - x 6) R := by
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hRc : R = (-xs) • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1) := by rw [hR]
  have E61 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  rw [det3_cc hB E61 hRc]
  nlinarith [mul_pos hx hdd0]

/-- Facet `4` strictly down along the tilt `-A`. -/
theorem n4_tiltA (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, x 0 - x 1⟫ := by
  rw [F.inner_sub, F.zero 4 0 (by decide)]
  nlinarith [F.neg 4 1 (by decide)]

end Minimality.A72
