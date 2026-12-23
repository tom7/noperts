module

public import Minimality.Type29.WallE01

/-!
# Type 29: `d = 1` tie (`g * n ≥ a * e`, `k < 1`) (`HT475a`)

Proves that for any `NF29 x` with `OB6 x`, `IsNopert`, `k < 1`, `h ≤ 1`, `1 < s`, `t < 1`,
`t * g > (s - 1) * e`, `0 < g = 1 + c - k`, and `g * n ≥ a * e` (including the exact tie
`d = 1`, i.e., `g * n = a * e`), we get `False` via a single lex view:

* Primary direction: `Y = -(g • (x 4 - x 1) + e • (x 5 - x 1))` (`v = (g, e, 0)` in `ffp` coords)
* Secondary tilt: `T = x 3 - x 1` (`vt = (0, 0, -1)` in `ffp` coords)
* Tertiary tilt: `W = 0`
* Upper facets: `{0, 1, 2, 3, 4, 6}` (`012, 015, 023, 035, 124, 234`)
* Lower facets: `{5, 7, 8}` (`1456, 346, 356`)
* Exact 4-cycle rim: `1 - 4 - 3 - 5`

In the `OB6` corner basis `(U, B, C) = (x 3 - x 6, x 4 - x 6, x 5 - x 6)`:
`S • Y = cB • B + cC • C` with `S = s + t - 1 > 0`, `cB = (1 - t) g + s e > 0`,
`cC = t g - (s - 1) e > 0`. Both weak failure orders on `1 - 4 - 3 - 5` immediately
contradict `0 < ⟪Y, Y⟫`:
* `4, 5 ≤ 1, 3`: `⟪B, Y⟫ ≤ ⟪U, Y⟫ ≤ 0` and `⟪C, Y⟫ ≤ ⟪U, Y⟫ ≤ 0` ⇒ `⟪Y, Y⟫ ≤ 0`.
* `1, 3 ≤ 4, 5`: `(1 - t) ⟪B, Y⟫ + t ⟪C, Y⟫ ≤ 0` and `s ⟪B, Y⟫ ≤ (s - 1) ⟪C, Y⟫`
  together with `0 < cB ⟪B, Y⟫ + cC ⟪C, Y⟫` give `S e ⟪C, Y⟫ < 0` ⇒ `⟪C, Y⟫ < 0`
  ⇒ `⟪B, Y⟫ < 0` ⇒ `⟪Y, Y⟫ < 0`.

-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG
open Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.TieD1
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.SVC Minimality.SVCC Minimality.LexCell

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

private lemma inner_N_neg (N : NF29 x) (L : Lt N a b h c e k s t) (v0 v1 v2 : ℝ) (i : Fin 9) :
    ⟪(s0x_fac29 N.facets).N i, -(v0 • (x 4 - x 1) + v1 • (x 5 - x 1) + v2 • (x 3 - x 1))⟫ =
      N.D ^ 2 * ffp a b h c e k s t v0 v1 v2 i := by
  have hY : -(v0 • (x 4 - x 1) + v1 • (x 5 - x 1) + v2 • (x 3 - x 1)) = Y N v0 v1 v2 := by
    simp only [Y]
  rw [hY]
  have hY' : Y N v0 v1 v2 = (-v0) • (x 4 - x 1) + (-v1) • (x 5 - x 1) + (-v2) • (x 3 - x 1) := by
    simp only [Y]; module
  rw [hY', inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, facing_eq, facing_eq, facing_eq]
  have ha' : N.a0 = -a := by linarith [L.ha]
  have hb' : N.b0 = b := L.hb.symm
  have hh' : N.h0 = h := L.hh.symm
  have hc' : N.a2 = -c := by linarith [L.hc]
  have he' : N.b2 = -e := by linarith [L.he]
  have hk' : N.h2 = k := L.hk.symm
  have hs' : N.s = s := L.hs.symm
  have ht' : N.t = t := L.ht.symm
  fin_cases i
  · simp [slk_012, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_015, ffp, ha', hh', hc', hk']; ring
  · simp [slk_023, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_035, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_124, ffp, hb', hh', he', hk']; ring
  · simp [slk_1456, ffp, hh', hk']; ring
  · simp [slk_234, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_346, ffp, ha', hb', hh', hc', he', hk', hs', ht']; ring
  · simp [slk_356, ffp, ha', hb', hh', hc', he', hk', hs', ht']; ring

end geom

section wall
open Finset
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarS
open Minimality.H29.WallE01
variable {x : Fin 7 → ℝ³}

end wall

end Minimality.H29.TieD1
