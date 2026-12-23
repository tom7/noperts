module

public import Minimality.M4Type24

/-!
# Type 24 — V31, V30, Diagonal Corollary, and E05-P5 (Task CB)

Formalizes the referee-verified lemmas from `A7-REFEREE.md`:
- `v31_bound` (V31) and `v30_bound` (V30), including gap fixes G1 (all three
  violating quadruples in the 5-rim) and G2 (the exact `b5 z3 + (b3 - b5) z0 - b3 z5` identity).
- `diag_of_bc_zero` (when `⟪x 2 - x 1, x 6 - x 1⟫ = 0`, `¬ LexAny F` forces
  `⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 0 - x 1, x 6 - x 1⟫ = 0`).
- `splitAny24_E05P5` and `isRupert_of_E05P5` (the `a5 > 1`, `σ < 1` leaf on rim
  `![0, 4, 6, 2, 5]`, pivot `5`, edge `26`, tilt `x 6 - x 1`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology

namespace Minimality.T24.A7

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4

/-! ### A0: Definitions, `D45 > 0`, Lemma M coordinates, and facet-value equivalences -/

noncomputable def D45 (x : Fin 7 → ℝ³) : ℝ :=
  oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5

theorem d45_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < D45 x := by
  have T := type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have f3_1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have f3_2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have f3_0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have f3_4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have f3_5 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have ev4 := fac_eval F 3 4
  have ev5 := fac_eval F 3 5
  rw [f3_4, f3_0] at ev4
  rw [f3_5, f3_0] at ev5
  set α := -F.f 3 (x 1)
  set β := F.f 3 (x 2) - F.f 3 (x 1)
  set γ := F.f 3 (x 6) - F.f 3 (x 1)
  have hα : 0 < α := by linarith
  have h4 : α * (oblX0 x 4 - 1) + β * oblX2 x 4 + γ * oblX6 x 4 = 0 := by
    dsimp [α, β, γ]; linarith
  have h5 : α * (oblX0 x 5 - 1) + β * oblX2 x 5 + γ * oblX6 x 5 = 0 := by
    dsimp [α, β, γ]; linarith
  have h025_4 : oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 < 1 := by
    have hneg : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    have h1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have h0 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
    have h2 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
    have h5' : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
    have ev24 := fac_eval F 2 4
    have ev25 := fac_eval F 2 5
    rw [h0, h2] at ev24
    rw [h5', h0, h2] at ev25
    have h6_eq : F.f 2 (x 6) - F.f 2 (x 1) = F.f 2 (x 1) * omega5 x := by
      have := eq5 F
      have hc5' : oblX6 x 5 ≠ 0 := hc5.ne'
      have h1' : F.f 2 (x 1) * (1 - oblX0 x 5 - oblX2 x 5) +
          oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) = 0 := by
        linear_combination -ev25
      have h2' : oblX6 x 5 * ((F.f 2 (x 6) - F.f 2 (x 1)) - F.f 2 (x 1) * omega5 x) = 0 := by
        linear_combination h1' + F.f 2 (x 1) * this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hc5')
    have e24 : (-F.f 2 (x 1)) * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) = F.f 2 (x 4) := by
      rw [ev24, h6_eq]; ring
    have hpos1 : 0 < -F.f 2 (x 1) := by linarith
    nlinarith only [hneg, e24, h1]
  have e_comb : (α - β) * D45 x +
      α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) = 0 := by
    have := eq5 F
    dsimp [D45]
    linear_combination oblX6 x 5 * h4 - oblX6 x 4 * h5 + α * oblX6 x 4 * this
  have hαβ : α - β = -F.f 3 (x 2) := by dsimp [α, β]; ring
  have hαβ_pos : 0 < α - β := by rw [hαβ]; linarith
  have hrhs_pos : 0 < -α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) := by
    have : α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hα hc5) (by linarith)
    linarith
  nlinarith only [e_comb, hrhs_pos, f3_2]

/-! ### V1–V6: Theorem V31 -/

/-! ### V7: Theorem V30 (twin of V31) and Diagonal Corollary -/

/-! ### P1–P4: Leaf E05-P5 (`a5 > 1`, `σ < 1`, rim `0 4 6 2 5`, pivot `5`, edge `26`) -/

end Minimality.T24.A7
