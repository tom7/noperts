module

public import Minimality.RDispatch24

@[expose] public section

/-!
# OmegaLeOne: `ω₃ ≤ 1` on the chamber forces `(ω₄ - 1)(ω₅ - 1) ≥ 4`

Carbon A422 (blind spot #1): with `Δ = ω₃ω₄ω₅ - ω₃ - ω₄ - ω₅ - 2 ≥ 0`, `ω₃ ≤ 1` gives
`ω₄ω₅ - 1 ≥ ω₃(ω₄ω₅ - 1) ≥ ω₄ + ω₅ + 2`, i.e. `(ω₄ - 1)(ω₅ - 1) ≥ 4`, so `ω₄, ω₅ > 1`.
Applies to G12 cells B and C (`omega3 x ≤ 1`).  (By the `pi24` symmetry the same holds for any one `ω ≤ 1`.)
-/

namespace Minimality.OmegaLeOne

/-- The algebra: `a ≤ 1` with `Δ(a,b,c) ≥ 0` and positive `a, b, c`. -/
theorem prod_ge_four {a b c : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (hΔ : 0 ≤ a * b * c - a - b - c - 2) : 4 ≤ (b - 1) * (c - 1) := by
  have hbc : 1 < b * c := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg ha.le (show 0 ≤ 1 - b * c by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right ha1 (show 0 ≤ b * c - 1 by linarith)]

theorem gt_one_of_prod {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h : 4 ≤ (b - 1) * (c - 1)) :
    1 < b ∧ 1 < c := by
  constructor
  · by_contra h1; push Not at h1
    rcases le_or_gt c 1 with h2 | h2
    · nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith) (show 0 ≤ 1 - c by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith) (show 0 ≤ c - 1 by linarith)]
  · by_contra h1; push Not at h1
    rcases le_or_gt b 1 with h2 | h2
    · nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith) (show 0 ≤ 1 - c by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ b - 1 by linarith) (show 0 ≤ 1 - c by linarith)]

/-- **`ω₃ ≤ 1` forces `(ω₄ - 1)(ω₅ - 1) ≥ 4`, hence `ω₄ > 1` and `ω₅ > 1`.** -/
theorem omega45_of_omega3_le_one {x : Fin 7 → ℝ³} (hC : Minimality.T24.CbarIn x) (h3 : Minimality.omega3 x ≤ 1) :
    4 ≤ (Minimality.omega4 x - 1) * (Minimality.omega5 x - 1) ∧ 1 < Minimality.omega4 x ∧ 1 < Minimality.omega5 x := by
  obtain ⟨h3p, h4p, h5p, hD⟩ := hC
  have hD' : 0 ≤ Minimality.omega3 x * Minimality.omega4 x * Minimality.omega5 x - Minimality.omega3 x -
      Minimality.omega4 x - Minimality.omega5 x - 2 := hD
  have h := prod_ge_four h3p h3 h4p h5p hD'
  exact ⟨h, gt_one_of_prod h4p h5p h⟩

end Minimality.OmegaLeOne
