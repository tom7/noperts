module

public import Minimality.SilS0XC
public import Minimality.TentApex
public import Minimality.Type24OutsideCbar
public import Minimality.M4Sym24
public import Minimality.Type29.Hole
public import Minimality.GenQuad
public import Minimality.CSLCorner

/-!
# Type 24, region A1 on the tie: `a1_tie_rupert`

Main glue theorem for region `A1` (`1 < oblX0 x 5`, `F.f 8 (x 0) ≤ F.f 8 (x 5)`) on the tie
`⟪x 2 - x 5, x 5 - x 0⟫ = 0`.

- On the corner `W = {E13 = E23 = 0}`, `CSLCorner.csl24` closes the configuration (`IsRupert`),
  with `csl24_h16_of_region` supplying `h1, h6` and `csl24_hq_of_frame` supplying `hq`
  (derived from `x4_frame` when `σ < 1`, and from `hc63_sig1` when `σ = 1`).
- Outside `W`, dispatching on `⟪F.N 1, bT25 x⟫` (`t25_016`), `⟪F.N 8, bT25 x⟫`, and `⟪F.N 8, bT26 x⟫`
  applies the six tie covers (`Type24TieCover`, `Type24TieCover2`, `Type24TieSigma`, `Type24TieLex`)
  to derive `LexAny F`, contradicting `Hole24R`.
- Without `0 < det24 x`, `a1_tie_rupert` reduces `det24 x < 0` to `0 < det24 (fun i => -x i)` by
  point reflection (`facNeg`, `isRupert_image_smul (-1)`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.A1

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24 Minimality.GenQuad

/-! ### Derived region and frame lemmas -/

/-- `D45 > 0` (`oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5 > 0`) from `F` alone. -/
theorem D45_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5 := by
  have T := type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have ev34 := fac_eval F 3 4
  have ev35 := fac_eval F 3 5
  rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide)] at ev34
  rw [F.zero 3 0 (by decide), F.zero 3 5 (by decide)] at ev35
  set α := -F.f 3 (x 1)
  set β := F.f 3 (x 2) - F.f 3 (x 1)
  set γ := F.f 3 (x 6) - F.f 3 (x 1)
  have hα : 0 < α := by linarith [F.neg 3 1 (by decide)]
  have h4 : α * (oblX0 x 4 - 1) + β * oblX2 x 4 + γ * oblX6 x 4 = 0 := by
    dsimp [α, β, γ]; linarith
  have h5 : α * (oblX0 x 5 - 1) + β * oblX2 x 5 + γ * oblX6 x 5 = 0 := by
    dsimp [α, β, γ]; linarith
  have h025_4 : oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 < 1 := by
    have hneg : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    have h1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have ev24 := fac_eval F 2 4
    have ev25 := fac_eval F 2 5
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev24
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev25
    have h6_eq : F.f 2 (x 6) - F.f 2 (x 1) = F.f 2 (x 1) * omega5 x := by
      have := eq5 F
      have h1' : F.f 2 (x 1) * (1 - oblX0 x 5 - oblX2 x 5) +
          oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) = 0 := by linear_combination -ev25
      have h2' : oblX6 x 5 * ((F.f 2 (x 6) - F.f 2 (x 1)) - F.f 2 (x 1) * omega5 x) = 0 := by
        linear_combination h1' + F.f 2 (x 1) * this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hc5.ne')
    have e24 : (-F.f 2 (x 1)) * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) = F.f 2 (x 4) := by
      rw [ev24, h6_eq]; ring
    have hpos1 : 0 < -F.f 2 (x 1) := by linarith
    nlinarith
  have e_comb : (α - β) * (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) +
      α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) = 0 := by
    have := eq5 F
    linear_combination oblX6 x 5 * h4 - oblX6 x 4 * h5 + α * oblX6 x 4 * this
  have hαβ : α - β = -F.f 3 (x 2) := by dsimp [α, β]; ring
  have hαβ_pos : 0 < α - β := by rw [hαβ]; linarith [F.neg 3 2 (by decide)]
  have hrhs_pos : 0 < -α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) := by
    have : α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hα hc5) (by linarith)
    linarith
  nlinarith

/-! ### Minimal sample-fact bundle for `a1_tie_rupert` -/

/-! ### Core tie theorem (`0 < det24 x`) -/

/-! ### Point-reflection wlog (`det24 x < 0` → `0 < det24 (-x)`) -/

/-- Point-reflected `S0xFac` for `fun i => -x i`. -/
def facNeg {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) : S0xFac m S (fun i => -x i) where
  f t y := F.f t (-y)
  N t := -F.N t
  hN t y z := by
    rw [F.hN t (-y) (-z), inner_neg_left, ← inner_neg_right]
    congr 1; abel
  zero t i hi := by simp [F.zero t i hi]
  neg t i hi := by simp [F.neg t i hi]

end Minimality.T24.A1
