module

public import Minimality.Type24SplitWall

/-!
# Type24CoreWalls: Core-wall form of the `OB1` open statement (Task GJ)

Adversarial sampling shows that 20 walls (40 items including their `π_24` twins) certify every
sampled in-region point `(CbarIn x, OB1 x)`. All 20 `WallE_*` definitions already live in
`Type24WallsAll.lean` (with `0164.t8_63_43` appearing as `WallE_cell0164_t8_43_63`, the same
open segment with reversed endpoint order `[43, 63]` vs `[63, 43]`, and `Cp` appearing as `cellCp`).

## The 20 Core Walls (GJ2)

1. **`A2.t7_32_62` (`WallE_cellA2_t7_32_62`):** Cell `cellA2` (rim `0.5.3.6.1`, up-set
   `U_A2 = {1, 3, 4, 8}`), facet `7` (`236`), open segment `[x_3 - x_2, x_6 - x_2]`. `WallE`
   states that no point on this open segment satisfies `0 < ⟪F.N 1, ·⟫`, `0 < ⟪F.N 3, ·⟫`,
   `0 < ⟪F.N 4, ·⟫` together with the `cellA2` `rForm` (`s = 0` at rim index `2` (`3`))
   inequalities.

2. **`A2.t5_12_62` (`WallE_cellA2_t5_12_62`):** Cell `cellA2` (rim `0.5.3.6.1`, up-set
   `U_A2 = {1, 3, 4, 8}`), facet `5` (`126`), open segment `[x_1 - x_2, x_6 - x_2]`. `WallE`
   states that no point on this open segment satisfies `0 < ⟪F.N 3, ·⟫`, `0 < ⟪F.N 4, ·⟫`,
   `0 < ⟪F.N 8, ·⟫` together with the `cellA2` `rForm` (`s = 0` at rim index `1` (`5`))
   inequalities.

3. **`0164.t0_02_12` (`WallE_cell0164_t0_02_12`):** Cell `cell0164` (rim `0.1.6.4`, up-set
   `{1, 4}`), facet `0` (`012`), open segment `[x_0 - x_2, x_1 - x_2]`. `WallE` states that no
   point on this open segment satisfies `⟪F.N 3, ·⟫ < 0`, `0 < ⟪F.N 4, ·⟫`, `⟪F.N 8, ·⟫ < 0`
   together with the `cell0164` `rForm` (`s = 0` at rim index `3` (`4`)) inequalities.

4. **`0164.t5_12_62` (`WallE_cell0164_t5_12_62`):** Cell `cell0164` (rim `0.1.6.4`, up-set
   `{1, 4}`), facet `5` (`126`), open segment `[x_1 - x_2, x_6 - x_2]`. `WallE` states that no
   point on this open segment satisfies `⟪F.N 3, ·⟫ < 0`, `0 < ⟪F.N 4, ·⟫`, `⟪F.N 8, ·⟫ < 0`
   together with the `cell0164` `rForm` (`s = 0` at rim index `1` (`1`)) inequalities.

5. **`0164.t3_03_43` (`WallE_cell0164_t3_03_43`):** Cell `cell0164` (rim `0.1.6.4`, up-set
   `{1, 4}`), facet `3` (`0345`), open segment `[x_0 - x_3, x_4 - x_3]`. `WallE` states that no
   point on this open segment satisfies `⟪F.N 0, ·⟫ < 0`, `0 < ⟪F.N 1, ·⟫`, `⟪F.N 2, ·⟫ < 0`,
   `⟪F.N 5, ·⟫ < 0` together with the `cell0164` `rForm` (`s = 0` at rim index `0` (`0`))
   inequalities.

6. **`A0.t2_20_50` (`WallE_cellA0_t2_20_50`):** Cell `cellA0` (rim `1.2.5.3.6`, up-set
   `U_A0 = {5, 6, 7}`), facet `2` (`025`), open segment `[x_2 - x_0, x_5 - x_0]`. `WallE`
   states that no point on this open segment satisfies `0 < ⟪F.N 5, ·⟫`, `0 < ⟪F.N 7, ·⟫`,
   `⟪F.N 8, ·⟫ < 0` together with the `cellA0` `rForm` (`s = 0` at rim index `0` (`1`))
   inequalities (equivalently, `SplitFamily` fails on `A0`; see `Type24SplitWall`).

7. **`B0.t2_20_50` (`WallE_cellB0_t2_20_50`):** Cell `cellB0` (rim `1.2.5.3.4.6`, up-set
   `U_B0 = {5, 6, 7, 8}`, self-dual under `π_24`), facet `2` (`025`), open segment
   `[x_2 - x_0, x_5 - x_0]`. `WallE` states that no point on this open segment satisfies
   `0 < ⟪F.N 5, ·⟫`, `0 < ⟪F.N 7, ·⟫`, `0 < ⟪F.N 8, ·⟫` together with the `cellB0` `rForm`
   (`s = 0` at rim index `0` (`1`)) inequalities.

8. **`A0.t0_10_20` (`WallE_cellA0_t0_10_20`):** Cell `cellA0` (rim `1.2.5.3.6`, up-set
   `U_A0 = {5, 6, 7}`), facet `0` (`012`), open segment `[x_1 - x_0, x_2 - x_0]`. `WallE`
   states that no point on this open segment satisfies `0 < ⟪F.N 6, ·⟫`, `0 < ⟪F.N 7, ·⟫`,
   `⟪F.N 8, ·⟫ < 0` together with the `cellA0` `rForm` (`s = 0` at rim index `0` (`1`))
   inequalities.

9. **`B0.t0_10_20` (`WallE_cellB0_t0_10_20`):** Cell `cellB0` (rim `1.2.5.3.4.6`, up-set
   `U_B0 = {5, 6, 7, 8}`, self-dual under `π_24`), facet `0` (`012`), open segment
   `[x_1 - x_0, x_2 - x_0]`. `WallE` states that no point on this open segment satisfies
   `0 < ⟪F.N 6, ·⟫`, `0 < ⟪F.N 7, ·⟫`, `0 < ⟪F.N 8, ·⟫` together with the `cellB0` `rForm`
   (`s = 0` at rim index `0` (`1`)) inequalities.

10. **`A2.t2_02_52` (`WallE_cellA2_t2_02_52`):** Cell `cellA2` (rim `0.5.3.6.1`, up-set
    `U_A2 = {1, 3, 4, 8}`), facet `2` (`025`), open segment `[x_0 - x_2, x_5 - x_2]`. `WallE`
    states that no point on this open segment satisfies `0 < ⟪F.N 1, ·⟫`, `0 < ⟪F.N 4, ·⟫`,
    `0 < ⟪F.N 8, ·⟫` together with the `cellA2` `rForm` (`s = 0` at rim index `0` (`0`))
    inequalities.

11. **`B2.t2_02_52` (`WallE_cellB2_t2_02_52`):** Cell `cellB2` (rim `0.5.3.4.6.1`, up-set
    `U_B2 = {1, 3, 4}`), facet `2` (`025`), open segment `[x_0 - x_2, x_5 - x_2]`. `WallE`
    states that no point on this open segment satisfies `0 < ⟪F.N 1, ·⟫`, `0 < ⟪F.N 4, ·⟫`,
    `⟪F.N 8, ·⟫ < 0` together with the `cellB2` `rForm` (`s = 0` at rim index `0` (`0`))
    inequalities.

12. **`A2.t8_43_46` (`WallE_cellA2_t8_43_46`):** Cell `cellA2` (rim `0.5.3.6.1`, up-set
    `U_A2 = {1, 3, 4, 8}`), facet `8` (`346`), open segment `[x_4 - x_3, x_4 - x_6]`. `WallE`
    states that no point on this open segment satisfies `⟪F.N 0, ·⟫ < 0`, `0 < ⟪F.N 1, ·⟫`,
    `⟪F.N 2, ·⟫ < 0`, `⟪F.N 5, ·⟫ < 0`, `⟪F.N 6, ·⟫ < 0` together with the `cellA2` `rForm`
    (`s = 0` at rim index `0` (`0`)) inequalities.

13. **`B2.t8_43_46` (`WallE_cellB2_t8_43_46`):** Cell `cellB2` (rim `0.5.3.4.6.1`, up-set
    `U_B2 = {1, 3, 4}`), facet `8` (`346`), open segment `[x_4 - x_3, x_4 - x_6]`. `WallE`
    states that no point on this open segment satisfies `⟪F.N 0, ·⟫ < 0`, `0 < ⟪F.N 1, ·⟫`,
    `⟪F.N 2, ·⟫ < 0`, `⟪F.N 5, ·⟫ < 0`, `⟪F.N 6, ·⟫ < 0` together with the `cellB2` `rForm`
    (`s = 0` at rim index `3` (`4`)) inequalities.

14. **`0164.t8_63_43` (`WallE_cell0164_t8_43_63`):** Cell `cell0164` (rim `0.1.6.4`, up-set
    `{1, 4}`), facet `8` (`346`), open segment `[x_4 - x_3, x_6 - x_3]` (same open segment as
    `63_43` with reversed endpoints). `WallE` states that no point on this open segment satisfies
    `⟪F.N 0, ·⟫ < 0`, `0 < ⟪F.N 1, ·⟫`, `⟪F.N 2, ·⟫ < 0`, `⟪F.N 5, ·⟫ < 0` together with the
    `cell0164` `rForm` (`s = 0` at rim index `3` (`4`)) inequalities.

15. **`A0.t5_21_61` (`WallE_cellA0_t5_21_61`):** Cell `cellA0` (rim `1.2.5.3.6`, up-set
    `U_A0 = {5, 6, 7}`), facet `5` (`126`), open segment `[x_2 - x_1, x_6 - x_1]`. `WallE`
    states that no point on this open segment satisfies `⟪F.N 2, ·⟫ < 0`, `⟪F.N 3, ·⟫ < 0`,
    `⟪F.N 4, ·⟫ < 0`, `0 < ⟪F.N 6, ·⟫`, `⟪F.N 8, ·⟫ < 0` together with the `cellA0` `rForm`
    (`s = 0` at rim index `0` (`1`)) inequalities.

16. **`B0.t5_21_61` (`WallE_cellB0_t5_21_61`):** Cell `cellB0` (rim `1.2.5.3.4.6`, up-set
    `U_B0 = {5, 6, 7, 8}`, self-dual under `π_24`), facet `5` (`126`), open segment
    `[x_2 - x_1, x_6 - x_1]`. `WallE` states that no point on this open segment satisfies
    `⟪F.N 2, ·⟫ < 0`, `⟪F.N 3, ·⟫ < 0`, `⟪F.N 4, ·⟫ < 0`, `0 < ⟪F.N 6, ·⟫`, `0 < ⟪F.N 8, ·⟫`
    together with the `cellB0` `rForm` (`s = 0` at rim index `0` (`1`)) inequalities.

17. **`P.t5_21_61` (`WallE_cellP_t5_21_61`):** Cell `cellP` (rim `0.4.6.2.5`, up-set
    `{3, 6, 7, 8}`, self-dual under `π_24`), facet `5` (`126`), open segment
    `[x_2 - x_1, x_6 - x_1]`. `WallE` states that no point on this open segment satisfies
    `⟪F.N 2, ·⟫ < 0`, `0 < ⟪F.N 3, ·⟫`, `⟪F.N 4, ·⟫ < 0`, `0 < ⟪F.N 6, ·⟫`, `0 < ⟪F.N 8, ·⟫`
    together with the `cellP` `rForm` (`s = 0` at rim index `1` (`4`)) inequalities.

18. **`Cp.t7_32_36` (`WallE_cellCp_t7_32_36`):** Cell `cellC'` (rim `0.5.2.6`, up-set
    `U0526 = {3, 4, 6, 7, 8}`), facet `7` (`236`), open segment `[x_3 - x_2, x_3 - x_6]`.
    `WallE` states that no point on this open segment satisfies `⟪F.N 0, ·⟫ < 0`,
    `⟪F.N 1, ·⟫ < 0`, `⟪F.N 2, ·⟫ < 0`, `0 < ⟪F.N 4, ·⟫` together with the `cellC'` `rForm`
    (`s = 0` at rim index `0` (`0`)) inequalities.

19. **`0536.t4_40_46` (`WallE_cell0536_t4_40_46`):** Cell `cell0536` (rim `0.6.3.5`, up-set
    `U0536 = {3, 4, 8}`), facet `4` (`046`), open segment `[x_4 - x_0, x_4 - x_6]`. `WallE`
    states that no point on this open segment satisfies `⟪F.N 0, ·⟫ < 0`, `⟪F.N 2, ·⟫ < 0`,
    `⟪F.N 5, ·⟫ < 0`, `⟪F.N 6, ·⟫ < 0`, `⟪F.N 7, ·⟫ < 0` together with the `cell0536` `rForm`
    (`s = 0` at rim index `1` (`6`)) inequalities.

20. **`C.t1_01_61` (`WallE_cellC_t1_01_61`):** Cell `cellC` (rim `0.5.2.3.6`, up-set
    `{3, 4, 6, 8}`), facet `1` (`016`), open segment `[x_0 - x_1, x_6 - x_1]`. `WallE` states
    that no point on this open segment satisfies `⟪F.N 2, ·⟫ < 0`, `0 < ⟪F.N 3, ·⟫`,
    `0 < ⟪F.N 6, ·⟫`, `⟪F.N 7, ·⟫ < 0`, `0 < ⟪F.N 8, ·⟫` together with the `cellC` `rForm`
    (`s = 0` at rim index `0` (`0`)) inequalities.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

namespace Minimality.T24.Cell

/-- Conjunction of the 20 core `WallE` predicates on `(x, F)`. -/
def CoreWallE1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  WallE_cellA2_t7_32_62 x F ∧
  WallE_cellA2_t5_12_62 x F ∧
  WallE_cell0164_t0_02_12 x F ∧
  WallE_cell0164_t5_12_62 x F ∧
  WallE_cell0164_t3_03_43 x F ∧
  WallE_cellA0_t2_20_50 x F ∧
  WallE_cellB0_t2_20_50 x F ∧
  WallE_cellA0_t0_10_20 x F ∧
  WallE_cellB0_t0_10_20 x F ∧
  WallE_cellA2_t2_02_52 x F ∧
  WallE_cellB2_t2_02_52 x F ∧
  WallE_cellA2_t8_43_46 x F ∧
  WallE_cellB2_t8_43_46 x F ∧
  WallE_cell0164_t8_43_63 x F ∧
  WallE_cellA0_t5_21_61 x F ∧
  WallE_cellB0_t5_21_61 x F ∧
  WallE_cellP_t5_21_61 x F ∧
  WallE_cellCp_t7_32_36 x F ∧
  WallE_cell0536_t4_40_46 x F ∧
  WallE_cellC_t1_01_61 x F

/-- Conjunction of the 20 core walls on `(x, F)` and on the `π_24` twin `(x ∘ Sym.pi24, Sym.sym24 F)` (40 items). -/
def CoreWallE (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  CoreWallE1 x F ∧ CoreWallE1 (x ∘ Sym.pi24) (Sym.sym24 F)

private lemma coreWallE1_of_allWallE {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : CoreWallE1 x F :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    , h.1⟩

/-- Projection from `AllWallE2` on both sides to `CoreWallE`. -/
theorem coreWallE_of_allWallE2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE2 x F) (h' : AllWallE2 (x ∘ Sym.pi24) (Sym.sym24 F)) : CoreWallE x F :=
  ⟨coreWallE1_of_allWallE h.1, coreWallE1_of_allWallE h'.1⟩

/-- Projection from the 1,023-wall `AllWallE2S` to `CoreWallE`. -/
theorem coreWallE_of_allWallE2S {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE2S x F) : CoreWallE x F :=
  let h12 := (allWallE2S_iff x F).1 h
  coreWallE_of_allWallE2 h12.1 h12.2

/-- **[OPEN] `CoreCover`**: on `CbarIn` and `OB1`, the 40-item `CoreWallE` is impossible. -/
def CoreCover : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → ¬ CoreWallE x F

/-- `CoreCover` implies `CellCoverEmptyAll2T`. -/
theorem cellCoverEmptyAll2T_of_coreCover (h : CoreCover) : CellCoverEmptyAll2T :=
  fun x F hC hO hS => h x F hC hO (coreWallE_of_allWallE2S hS)

/-- `CoreCover` rules out `HoleLeaf x F` on `CbarIn` and `OB1`. -/
theorem not_holeLeaf_of_coreCover (h : CoreCover) {x : Fin 7 → ℝ³} (_hC : CbarIn x)
    (hO : H24K.SAT.OB1 x) (F : S0xFac 9 s0x_S24 x) : ¬ HoleLeaf x F :=
  not_holeLeaf_of_cellCoverEmptyAll2T (cellCoverEmptyAll2T_of_coreCover h) x F hO

/-- `CoreCover` closes `OpenOB1`. -/
theorem openOB1_of_coreCover (h : CoreCover) : OpenOB1 :=
  openOB1_of_cellCoverEmptyAll2T (cellCoverEmptyAll2T_of_coreCover h)

end Minimality.T24.Cell
